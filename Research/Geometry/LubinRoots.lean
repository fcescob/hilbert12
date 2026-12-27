import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.RationalRoot

/-! First and primitive second roots of the split Lubin coordinate. -/
noncomputable section
namespace TorsionFields.Geometry.LubinCoordinates
open Polynomial IsLocalRing

variable {p : ℕ} [hp : Fact p.Prime]

/-- The coordinate on points of any integral-base algebra. -/
def phi {A : Type*} [CommRing A] [Algebra ℤ_[p] A] (a : ℤ_[p]) (z : A) : A :=
  z ^ p + algebraMap ℤ_[p] A ((p : ℤ_[p]) * a) * z

def firstPolyInt (a : ℤ_[p]) : ℤ_[p][X] := X ^ p + C ((p : ℤ_[p]) * a) * X

def secondPolyInt (a : ℤ_[p]) : ℤ_[p][X] := firstPolyInt a ^ (p - 1) + C ((p : ℤ_[p]) * a)

/-- The full first fiber above zero, including zero itself. -/
def firstPoly (a : ℤ_[p]) : ℚ_[p][X] := (firstPolyInt a).map (algebraMap ℤ_[p] ℚ_[p])

/-- The second fiber with the first fiber removed. -/
def secondPoly (a : ℤ_[p]) : ℚ_[p][X] := (secondPolyInt a).map (algebraMap ℤ_[p] ℚ_[p])

theorem firstPoly_eq (a : ℤ_[p]) :
    firstPoly a = X ^ p + C (algebraMap ℤ_[p] ℚ_[p] ((p : ℤ_[p]) * a)) * X := by
  rw [firstPoly, firstPolyInt, Polynomial.map_add, Polynomial.map_pow, map_X,
    Polynomial.map_mul, map_C, map_X]

theorem secondPoly_eq (a : ℤ_[p]) :
    secondPoly a = firstPoly a ^ (p - 1) + C (algebraMap ℤ_[p] ℚ_[p] ((p : ℤ_[p]) * a)) := by
  rw [secondPoly, secondPolyInt, Polynomial.map_add, Polynomial.map_pow, map_C, firstPoly]

section Degree
variable (a : ℤ_[p])

private lemma first_lower : (C ((p : ℤ_[p]) * a) * X).natDegree < (X ^ p : ℤ_[p][X]).natDegree := by
  apply (natDegree_C_mul_le _ _).trans_lt
  rw [natDegree_X, natDegree_X_pow]
  exact hp.out.one_lt

theorem monic_firstPolyInt : (firstPolyInt a).Monic :=
  (monic_X.pow p).add_of_left (degree_lt_degree (first_lower a))

theorem natDegree_firstPolyInt : (firstPolyInt a).natDegree = p := by
  rw [firstPolyInt, natDegree_add_eq_left_of_natDegree_lt (first_lower a), natDegree_X_pow]

theorem monic_secondPolyInt : (secondPolyInt a).Monic := by
  apply ((monic_firstPolyInt a).pow (p - 1)).add_of_left
  apply degree_lt_degree
  rw [natDegree_C, natDegree_pow, natDegree_firstPolyInt]
  exact Nat.mul_pos (Nat.sub_pos_of_lt hp.out.one_lt) hp.out.pos

theorem natDegree_secondPolyInt : (secondPolyInt a).natDegree = p * (p - 1) := by
  rw [secondPolyInt, natDegree_add_C, natDegree_pow, natDegree_firstPolyInt, Nat.mul_comm]

theorem monic_firstPoly : (firstPoly a).Monic := (monic_firstPolyInt a).map _

theorem monic_secondPoly : (secondPoly a).Monic := (monic_secondPolyInt a).map _

theorem natDegree_firstPoly : (firstPoly a).natDegree = p := by
  rw [firstPoly, (monic_firstPolyInt a).natDegree_map, natDegree_firstPolyInt]

theorem natDegree_secondPoly : (secondPoly a).natDegree = p * (p - 1) := by
  rw [secondPoly, (monic_secondPolyInt a).natDegree_map, natDegree_secondPolyInt]

end Degree

variable {a : ℤ_[p]}

theorem secondPolyInt_reduction (a : ℤ_[p]) :
    (secondPolyInt a).map PadicInt.toZMod = X ^ (p * (p - 1)) := by
  have hπ : PadicInt.toZMod ((p : ℤ_[p]) * a) = 0 := by
    rw [_root_.map_mul, map_natCast, ZMod.natCast_self, zero_mul]
  simp only [secondPolyInt, firstPolyInt, Polynomial.map_add, Polynomial.map_pow,
    Polynomial.map_mul, map_C, map_X, hπ, map_zero, zero_mul, add_zero, pow_mul]

/-- Modulo the maximal ideal only the leading term survives, and the constant
coefficient is the chosen uniformizer, even for `p = 2`. -/
theorem secondPolyInt_isEisensteinAt (ha : IsUnit a) :
    (secondPolyInt a).IsEisensteinAt (maximalIdeal ℤ_[p]) := by
  refine (monic_secondPolyInt a).isEisensteinAt_of_mem_of_notMem
    (maximalIdeal.isMaximal _).ne_top ?_ ?_
  · intro n hn
    rw [natDegree_secondPolyInt] at hn
    rw [← PadicInt.ker_toZMod, RingHom.mem_ker, ← coeff_map, secondPolyInt_reduction,
      coeff_X_pow, ite_eq_right hn.ne]
  · rw [coeff_zero_eq_eval_zero, secondPolyInt, firstPolyInt, eval_add, eval_pow,
      eval_add, eval_pow, eval_X, zero_pow hp.out.ne_zero, eval_mul, eval_X, mul_zero,
      add_zero, zero_pow (Nat.sub_pos_of_lt hp.out.one_lt).ne', zero_add, eval_C,
      PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
      sq, mul_dvd_mul_iff_left PadicInt.prime_p.ne_zero]
    exact fun h => PadicInt.prime_p.not_isUnit (isUnit_of_dvd_unit h ha)

theorem irreducible_secondPoly (ha : IsUnit a) : Irreducible (secondPoly a) := by
  apply (monic_secondPolyInt a).irreducible_iff_irreducible_map_fraction_map.mp
  apply (secondPolyInt_isEisensteinAt ha).irreducible inferInstance (monic_secondPolyInt a).isPrimitive
  rw [natDegree_secondPolyInt]
  exact Nat.mul_pos hp.out.pos (Nat.sub_pos_of_lt hp.out.one_lt)

private lemma parameter_ne_zero (ha : IsUnit a) :
    algebraMap ℤ_[p] ℚ_[p] ((p : ℤ_[p]) * a) ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (mul_ne_zero PadicInt.prime_p.ne_zero ha.ne_zero)

theorem separable_firstPoly (ha : IsUnit a) : (firstPoly a).Separable := by
  let c := algebraMap ℤ_[p] ℚ_[p] ((p : ℤ_[p]) * a)
  have hc : c ≠ 0 := parameter_ne_zero ha
  have hn := (Nat.sub_pos_of_lt hp.out.one_lt).ne'
  have he : firstPoly a = X * (X ^ (p - 1) - C (-c)) := by
    rw [firstPoly_eq, map_neg, sub_neg_eq_add, mul_add, ← pow_succ',
      Nat.sub_add_cancel hp.out.one_le, mul_comm X (C c)]
  rw [he]
  refine separable_X.mul (separable_X_pow_sub_C _ (Nat.cast_ne_zero.mpr hn) (neg_ne_zero.mpr hc)) ?_
  rw [irreducible_X.coprime_iff_not_dvd, X_dvd_iff, coeff_zero_eq_eval_zero, eval_sub,
    eval_pow, eval_X, zero_pow hn, eval_C, zero_sub, neg_neg]
  exact hc

section Fields
variable {F : Type*} [Field F] [Algebra ℚ_[p] F]

theorem card_firstPoly_rootSet (ha : IsUnit a)
    (hs : ((firstPoly a).map (algebraMap ℚ_[p] F)).Splits) :
    Fintype.card ((firstPoly a).rootSet F) = p :=
  (card_rootSet_eq_natDegree (separable_firstPoly ha) hs).trans (natDegree_firstPoly a)

theorem card_secondPoly_rootSet (ha : IsUnit a)
    (hs : ((secondPoly a).map (algebraMap ℚ_[p] F)).Splits) :
    Fintype.card ((secondPoly a).rootSet F) = p * (p - 1) :=
  (card_rootSet_eq_natDegree (irreducible_secondPoly ha).separable hs).trans (natDegree_secondPoly a)

theorem aeval_firstPoly_eq (a : ℤ_[p]) (z : F) :
    aeval z (firstPoly a) = z ^ p +
      algebraMap ℚ_[p] F (algebraMap ℤ_[p] ℚ_[p] ((p : ℤ_[p]) * a)) * z := by
  rw [firstPoly_eq, _root_.map_add, _root_.map_pow, aeval_X, _root_.map_mul, aeval_C, aeval_X]

theorem aeval_secondPoly_eq (a : ℤ_[p]) (z : F) :
    aeval z (secondPoly a) = aeval z (firstPoly a) ^ (p - 1) +
      algebraMap ℚ_[p] F (algebraMap ℤ_[p] ℚ_[p] ((p : ℤ_[p]) * a)) := by
  rw [secondPoly_eq, _root_.map_add, _root_.map_pow, aeval_C]

/-- This formulation needs only the base field action, not an integral scalar tower. -/
theorem mem_secondPoly_rootSet_iff (ha : IsUnit a) {z : F} :
    z ∈ (secondPoly a).rootSet F ↔
      aeval (aeval z (firstPoly a)) (firstPoly a) = 0 ∧ aeval z (firstPoly a) ≠ 0 := by
  have he : aeval (aeval z (firstPoly a)) (firstPoly a) =
      aeval z (secondPoly a) * aeval z (firstPoly a) := by
    rw [aeval_firstPoly_eq, aeval_secondPoly_eq, add_mul, ← pow_succ, Nat.sub_add_cancel hp.out.one_le]
  rw [mem_rootSet, and_iff_right (monic_secondPoly a).ne_zero, he]
  constructor
  · intro hz
    refine ⟨by rw [hz, zero_mul], fun h => ?_⟩
    rw [aeval_secondPoly_eq, h, zero_pow (Nat.sub_pos_of_lt hp.out.one_lt).ne', zero_add] at hz
    exact (map_ne_zero_iff _ (algebraMap ℚ_[p] F).injective).mpr (parameter_ne_zero ha) hz
  · exact fun ⟨h, hn⟩ => (mul_eq_zero.mp h).resolve_right hn

variable [Algebra ℤ_[p] F] [IsScalarTower ℤ_[p] ℚ_[p] F]

theorem aeval_firstPoly (a : ℤ_[p]) (z : F) : aeval z (firstPoly a) = phi a z := by
  rw [aeval_firstPoly_eq, phi, IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] F]

theorem aeval_secondPoly (a : ℤ_[p]) (z : F) :
    aeval z (secondPoly a) = phi a z ^ (p - 1) + algebraMap ℤ_[p] F ((p : ℤ_[p]) * a) := by
  rw [aeval_secondPoly_eq, aeval_firstPoly, IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] F]

theorem mem_firstPoly_rootSet_iff (a : ℤ_[p]) {z : F} :
    z ∈ (firstPoly a).rootSet F ↔ phi a z = 0 := by
  rw [mem_rootSet, and_iff_right (monic_firstPoly a).ne_zero, aeval_firstPoly]

theorem mem_secondPoly_rootSet_iff_phi (ha : IsUnit a) {z : F} :
    z ∈ (secondPoly a).rootSet F ↔ (phi a)^[2] z = 0 ∧ phi a z ≠ 0 := by
  rw [mem_secondPoly_rootSet_iff ha, aeval_firstPoly, aeval_firstPoly]
  rfl

end Fields

section Orbit
variable {F : Type*} [Field F] [Algebra ℚ_[p] F] {z : F}

theorem secondPoly_eq_minpoly (ha : IsUnit a) (hz : z ∈ (secondPoly a).rootSet F) :
    secondPoly a = minpoly ℚ_[p] z :=
  minpoly.eq_of_irreducible_of_monic (irreducible_secondPoly ha) (mem_rootSet.mp hz).2
    (monic_secondPoly a)

variable [Normal ℚ_[p] F]

/-- Normality alone suffices: the presence of one primitive root forces splitting. -/
theorem orbit_eq_secondPoly_rootSet (ha : IsUnit a) (hz : z ∈ (secondPoly a).rootSet F) :
    MulAction.orbit Gal(F/ℚ_[p]) z = (secondPoly a).rootSet F := by
  have hi : IsIntegral ℚ_[p] z := ⟨_, monic_secondPoly a, (mem_rootSet.mp hz).2⟩
  ext y
  rw [MulAction.mem_orbit_iff, secondPoly_eq_minpoly ha hz, ← isConjRoot_iff_mem_minpoly_rootSet hi]
  exact ⟨fun h => (isConjRoot_iff_exists_algEquiv.mpr h).symm,
    fun h => isConjRoot_iff_exists_algEquiv.mp h.symm⟩

theorem natCard_orbit_secondPoly (ha : IsUnit a) (hz : z ∈ (secondPoly a).rootSet F) :
    Nat.card (MulAction.orbit Gal(F/ℚ_[p]) z) = p * (p - 1) := by
  rw [orbit_eq_secondPoly_rootSet ha hz, Nat.card_eq_fintype_card]
  apply card_secondPoly_rootSet ha
  rw [secondPoly_eq_minpoly ha hz]
  exact Normal.splits inferInstance z

end Orbit

section Integral
variable {R : Type*} [CommRing R] [Algebra ℤ_[p] R]

theorem aeval_firstPolyInt (a : ℤ_[p]) (x : R) : aeval x (firstPolyInt a) = phi a x := by
  rw [firstPolyInt, _root_.map_add, _root_.map_pow, aeval_X, _root_.map_mul, aeval_C, aeval_X, phi]

theorem aeval_secondPolyInt (a : ℤ_[p]) (x : R) :
    aeval x (secondPolyInt a) = phi a x ^ (p - 1) + algebraMap ℤ_[p] R ((p : ℤ_[p]) * a) := by
  rw [secondPolyInt, _root_.map_add, _root_.map_pow, aeval_firstPolyInt, aeval_C]

section Reduction
variable [IsLocalRing R] [CharP (ResidueField R) p]

theorem residue_phi (a : ℤ_[p]) (x : R) : residue R (phi a x) = residue R x ^ p := by
  rw [phi, _root_.map_add, _root_.map_pow, _root_.map_mul, _root_.map_mul (algebraMap ℤ_[p] R),
    map_natCast, _root_.map_mul, map_natCast, CharP.cast_eq_zero, zero_mul, zero_mul, add_zero]

theorem phi_mem_maximalIdeal_iff (a : ℤ_[p]) (x : R) :
    phi a x ∈ maximalIdeal R ↔ x ∈ maximalIdeal R := by
  rw [← residue_eq_zero_iff, residue_phi, pow_eq_zero_iff hp.out.ne_zero, residue_eq_zero_iff]

theorem mem_maximalIdeal_of_phi_eq_zero {x : R} (h : phi a x = 0) : x ∈ maximalIdeal R :=
  (phi_mem_maximalIdeal_iff a x).mp (h.symm ▸ (maximalIdeal R).zero_mem)

end Reduction

variable (F : Type*) [Field F] [Algebra R F] [Algebra ℤ_[p] F] [IsScalarTower ℤ_[p] R F]

theorem algebraMap_phi (a : ℤ_[p]) :
    Function.Semiconj (algebraMap R F) (phi a) (phi a) := by
  intro x
  rw [phi, phi, _root_.map_add, _root_.map_pow, _root_.map_mul,
    IsScalarTower.algebraMap_apply ℤ_[p] R F]

variable [IsFractionRing R F] [Algebra ℚ_[p] F] [IsScalarTower ℤ_[p] ℚ_[p] F]

theorem algebraMap_mem_firstPoly_rootSet_iff (a : ℤ_[p]) (x : R) :
    algebraMap R F x ∈ (firstPoly a).rootSet F ↔ phi a x = 0 := by
  rw [mem_firstPoly_rootSet_iff, ← algebraMap_phi F a x,
    map_eq_zero_iff _ (IsFractionRing.injective R F)]

theorem algebraMap_mem_secondPoly_rootSet_iff (ha : IsUnit a) (x : R) :
    algebraMap R F x ∈ (secondPoly a).rootSet F ↔ (phi a)^[2] x = 0 ∧ phi a x ≠ 0 := by
  rw [mem_secondPoly_rootSet_iff_phi ha, ← (algebraMap_phi F a).iterate_right 2 x,
    ← algebraMap_phi F a x, map_eq_zero_iff _ (IsFractionRing.injective R F),
    map_ne_zero_iff _ (IsFractionRing.injective R F)]

variable (R) [IsLocalRing R] [IsIntegrallyClosed R]

/-- Monicity first puts a field root in the integrally closed ring; the
reduction of its equation then puts it in the maximal ideal. -/
private def diskRootEquiv (q : ℤ_[p][X]) (hq : q.Monic) (P : R → Prop)
    (hmem : ∀ x : R, algebraMap R F x ∈ (q.map (algebraMap ℤ_[p] ℚ_[p])).rootSet F ↔ P x)
    (hred : ∀ x : R, P x → x ∈ maximalIdeal R) :
    {x : maximalIdeal R // P x.val} ≃ (q.map (algebraMap ℤ_[p] ℚ_[p])).rootSet F :=
  Equiv.ofBijective (fun x => ⟨algebraMap R F x.val.val, (hmem _).mpr x.property⟩) (by
    constructor
    · intro x y he
      exact Subtype.ext (Subtype.ext (IsFractionRing.injective R F (congrArg Subtype.val he)))
    · rintro ⟨z, hz⟩
      have he := (mem_rootSet.mp hz).2
      rw [aeval_map_algebraMap] at he
      have hi : IsIntegral ℤ_[p] z := ⟨q, hq, he⟩
      obtain ⟨x, hx⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (hi.tower_top (A := R))
      have hP := (hmem x).mp (hx.symm ▸ hz)
      exact ⟨⟨⟨x, hred x hP⟩, hP⟩, Subtype.ext hx⟩)

variable [CharP (ResidueField R) p]

/-- The first disk fiber maps bijectively to the field roots, without a splitting assumption. -/
def firstRootEquiv (a : ℤ_[p]) :
    {x : maximalIdeal R // phi a x.val = 0} ≃ (firstPoly a).rootSet F :=
  diskRootEquiv R F _ (monic_firstPolyInt a) _ (algebraMap_mem_firstPoly_rootSet_iff F a)
    (fun _ hx => mem_maximalIdeal_of_phi_eq_zero hx)

/-- Only points of exact level two correspond to the Eisenstein polynomial. -/
def secondRootEquiv (ha : IsUnit a) :
    {x : maximalIdeal R // (phi a)^[2] x.val = 0 ∧ phi a x.val ≠ 0} ≃ (secondPoly a).rootSet F :=
  diskRootEquiv R F _ (monic_secondPolyInt a) _ (algebraMap_mem_secondPoly_rootSet_iff F ha)
    (fun x hx => (phi_mem_maximalIdeal_iff a x).mp
      (mem_maximalIdeal_of_phi_eq_zero (a := a) (x := phi a x) hx.1))

theorem firstRootEquiv_apply (a : ℤ_[p]) (x : {x : maximalIdeal R // phi a x.val = 0}) :
    (firstRootEquiv R F a x).val = algebraMap R F x.val.val := rfl

theorem secondRootEquiv_apply (ha : IsUnit a)
    (x : {x : maximalIdeal R // (phi a)^[2] x.val = 0 ∧ phi a x.val ≠ 0}) :
    (secondRootEquiv R F ha x).val = algebraMap R F x.val.val := rfl

theorem algebraMap_firstRootEquiv_symm (a : ℤ_[p]) (z : (firstPoly a).rootSet F) :
    algebraMap R F ((firstRootEquiv R F a).symm z).val.val = z.val :=
  congrArg Subtype.val ((firstRootEquiv R F a).apply_symm_apply z)

theorem algebraMap_secondRootEquiv_symm (ha : IsUnit a) (z : (secondPoly a).rootSet F) :
    algebraMap R F ((secondRootEquiv R F ha).symm z).val.val = z.val :=
  congrArg Subtype.val ((secondRootEquiv R F ha).apply_symm_apply z)

variable {F}

theorem natCard_firstRoots (ha : IsUnit a)
    (hs : ((firstPoly a).map (algebraMap ℚ_[p] F)).Splits) :
    Nat.card {x : maximalIdeal R // phi a x.val = 0} = p := by
  rw [Nat.card_congr (firstRootEquiv R F a), Nat.card_eq_fintype_card, card_firstPoly_rootSet ha hs]

theorem natCard_secondRoots (ha : IsUnit a)
    (hs : ((secondPoly a).map (algebraMap ℚ_[p] F)).Splits) :
    Nat.card {x : maximalIdeal R // (phi a)^[2] x.val = 0 ∧ phi a x.val ≠ 0} = p * (p - 1) := by
  rw [Nat.card_congr (secondRootEquiv R F ha), Nat.card_eq_fintype_card, card_secondPoly_rootSet ha hs]

end Integral

#print axioms secondPolyInt_isEisensteinAt
#print axioms irreducible_secondPoly
#print axioms natDegree_secondPoly
#print axioms mem_secondPoly_rootSet_iff_phi
#print axioms card_firstPoly_rootSet
#print axioms card_secondPoly_rootSet
#print axioms natCard_orbit_secondPoly
#print axioms firstRootEquiv
#print axioms secondRootEquiv
#print axioms natCard_firstRoots
#print axioms natCard_secondRoots
end TorsionFields.Geometry.LubinCoordinates
