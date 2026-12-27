import Research.Geometry.CompletedPrime
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.IntegralClosure.IntegralRestrict

/-! The integral closure in a finite extension of `ℚ_[p]`, with its maximal-adic
completeness and the restriction of field automorphisms. -/
noncomputable section
namespace TorsionFields.Geometry.PadicExtension
open IsLocalRing

section Locality
open scoped TensorProduct
variable {O R : Type*} [CommRing O] [CommRing R]

/-- The extension of the maximal ideal need not itself be maximal. -/
private theorem complete_map [IsLocalRing O] [IsNoetherianRing O]
    [IsAdicComplete (maximalIdeal O) O] [Algebra O R] [Module.Finite O R] :
    IsAdicComplete ((maximalIdeal O).map (algebraMap O R)) R := by
  let I := maximalIdeal O
  apply (IsAdicComplete.map_algebraMap_iff I R).mpr
  refine AdicCompletion.of_bijective_iff.mp ⟨AdicCompletion.of_injective _ _, ?_⟩
  let e := (TensorProduct.lid O R).symm.trans
    (TensorProduct.congr (AdicCompletion.ofLinearEquiv I O) (LinearEquiv.refl O R))
  have he : ⇑(AdicCompletion.of I R) = ⇑(AdicCompletion.ofTensorProduct I R) ∘ e := by
    funext x
    rw [Function.comp_apply, show e x = (1 : AdicCompletion I O) ⊗ₜ[O] x from rfl,
      AdicCompletion.ofTensorProduct_tmul, one_smul]
  rw [he]
  exact (AdicCompletion.ofTensorProduct_surjective_of_finite I R).comp e.surjective

open Polynomial in
/-- Lift an idempotent by `X² - X`. Its derivative squares to one even in
residue characteristic two. In a domain the lift is zero or one. -/
private theorem quotient_idempotent [IsDomain R] (I : Ideal R) [HenselianRing R I]
    (z : R ⧸ I) (hz : z * z = z) : z = 0 ∨ z = 1 := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  have hm : (X ^ 2 - X : R[X]).Monic := monic_X_pow_sub (by rw [degree_X]; norm_num)
  have hroot : eval x (X ^ 2 - X : R[X]) ∈ I := by
    rw [eval_sub, eval_pow, eval_X, sq, ← Ideal.Quotient.eq, _root_.map_mul, hz]
  have hu : IsUnit (Ideal.Quotient.mk I (eval x (derivative (X ^ 2 - X : R[X])))) := by
    simp only [derivative_X_pow, derivative_X, eval_sub, eval_mul, eval_C, eval_X,
      eval_one, _root_.map_sub, _root_.map_mul, _root_.map_one, Nat.cast_ofNat,
      Nat.reduceSub, pow_one]
    apply IsUnit.of_pow_eq_one (n := 2) _ (by decide)
    let t := Ideal.Quotient.mk I x
    calc
      (2 * t - 1) ^ 2 = 4 * (t * t - t) + 1 := by ring
      _ = 1 := by rw [show t * t = t from hz, sub_self, mul_zero, zero_add]
  obtain ⟨y, hy, he⟩ := HenselianRing.is_henselian _ hm x hroot hu
  rw [← Ideal.Quotient.eq.mpr he]
  rw [IsRoot.def, eval_sub, eval_pow, eval_X, sq] at hy
  have hh : y * (y - 1) = 0 := by rw [mul_sub, mul_one, hy]
  rcases mul_eq_zero.mp hh with h | h
  · exact Or.inl (by rw [h, _root_.map_zero])
  · exact Or.inr (by rw [sub_eq_zero.mp h, _root_.map_one])

/-- In an Artinian ring, stabilization of the powers of `x` gives an
idempotent generating a power of `(x)`. -/
private theorem unit_or_nilpotent [IsArtinianRing R]
    (h : ∀ z : R, z * z = z → z = 0 ∨ z = 1) (x : R) : IsUnit x ∨ IsNilpotent x := by
  obtain ⟨n, hn⟩ := IsArtinian.range_smul_pow_stabilizes R x
  let m := n + 1
  have hmem : x ^ m ∈ LinearMap.range (x ^ m • LinearMap.id : R →ₗ[R] R) := ⟨1, by simp⟩
  rw [← hn m (Nat.le_succ n), hn (m + m) ((Nat.le_succ n).trans (Nat.le_add_right m m))] at hmem
  obtain ⟨y, hy⟩ := hmem
  change x ^ (m + m) * y = x ^ m at hy
  rw [pow_add, mul_assoc] at hy
  have he : x ^ m * y * (x ^ m * y) = x ^ m * y := by
    rw [← mul_assoc, mul_comm (x ^ m * y) (x ^ m), hy]
  rcases h _ he with h0 | h1
  · rw [h0, mul_zero] at hy
    exact Or.inr ⟨m, hy.symm⟩
  · rw [show m = n + 1 from rfl, pow_succ', mul_assoc] at h1
    exact Or.inl (IsUnit.of_mul_eq_one _ h1)

attribute [local instance] Ideal.Quotient.field

/-- A domain finite over a complete Noetherian local ring is local. -/
theorem isLocalRing_of_finite (O : Type*) [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    [IsAdicComplete (maximalIdeal O) O] (R : Type*) [CommRing R] [IsDomain R]
    [Algebra O R] [Module.Finite O R] : IsLocalRing R := by
  let I := maximalIdeal O
  let J := I.map (algebraMap O R)
  have : Module.Finite (O ⧸ I) (R ⧸ J) := .of_restrictScalars_finite O _ _
  have : IsArtinianRing (R ⧸ J) := .of_finite (O ⧸ I) _
  have : IsAdicComplete J R := complete_map
  have := isLocalHom_of_le_jacobson_bot J (IsAdicComplete.le_jacobson_bot J)
  apply of_isUnit_or_isUnit_one_sub_self
  intro x
  rcases unit_or_nilpotent (quotient_idempotent J) (Ideal.Quotient.mk J x) with hu | hn
  · exact Or.inl (IsUnit.of_map _ _ hu)
  · right
    apply IsUnit.of_map (Ideal.Quotient.mk J)
    rw [map_sub, map_one]
    exact hn.isUnit_one_sub

end Locality

section Integers
variable (p : ℕ) [hp : Fact p.Prime] (F : Type*) [Field F] [Algebra ℤ_[p] F]

/-- The actual ring of integers, as a subring of the given field. -/
abbrev Integers := ↥(integralClosure ℤ_[p] F)

variable [Algebra ℚ_[p] F] [IsScalarTower ℤ_[p] ℚ_[p] F] [FiniteDimensional ℚ_[p] F]

scoped instance finite : Module.Finite ℤ_[p] (Integers p F) :=
  IsIntegralClosure.finite ℤ_[p] ℚ_[p] F _

scoped instance dedekind : IsDedekindDomain (Integers p F) :=
  IsIntegralClosure.isDedekindDomain ℤ_[p] ℚ_[p] F _

scoped instance fraction : IsFractionRing (Integers p F) F :=
  IsIntegralClosure.isFractionRing_of_finite_extension ℤ_[p] ℚ_[p] F _

scoped instance localRing : IsLocalRing (Integers p F) :=
  isLocalRing_of_finite ℤ_[p] _

omit [FiniteDimensional ℚ_[p] F] in
private theorem base_injective : Function.Injective (algebraMap ℤ_[p] (Integers p F)) := by
  intro x y he
  have h := congrArg (algebraMap (Integers p F) F) he
  rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_eq ℤ_[p] ℚ_[p] F] at h
  exact ((algebraMap ℚ_[p] F).injective.comp (IsFractionRing.injective ℤ_[p] ℚ_[p])) h

scoped instance localHom : IsLocalHom (algebraMap ℤ_[p] (Integers p F)) :=
  (algebraMap_isIntegral_iff.mpr (inferInstance : Algebra.IsIntegral ℤ_[p] (Integers p F))).isLocalHom
    (base_injective p F)

scoped instance discreteValuation : IsDiscreteValuationRing (Integers p F) := by
  have hn : ¬ IsField (Integers p F) := by
    intro hf
    have hmem : algebraMap ℤ_[p] (Integers p F) (p : ℤ_[p]) ∈ maximalIdeal (Integers p F) :=
      fun hu => PadicInt.prime_p.not_isUnit (IsUnit.of_map _ _ hu)
    rw [isField_iff_maximalIdeal_eq.mp hf, Ideal.mem_bot, map_eq_zero_iff _ (base_injective p F)] at hmem
    exact PadicInt.prime_p.ne_zero hmem
  exact ((IsDiscreteValuationRing.TFAE _ hn).out 1 3).mpr (dedekind p F)

scoped instance complete : IsAdicComplete (maximalIdeal (Integers p F)) (Integers p F) :=
  Disk.isAdicComplete_finite_local (finite p F)

scoped instance residueChar : CharP (ResidueField (Integers p F)) p :=
  CharP.of_ringHom_of_ne_zero ((ResidueField.map (algebraMap ℤ_[p] (Integers p F))).comp
    PadicInt.residueField.symm.toRingHom) p hp.out.ne_zero

/-- Restriction to integers is an isomorphism of automorphism groups. -/
def restrict : Gal(F/ℚ_[p]) ≃* (Integers p F ≃ₐ[ℤ_[p]] Integers p F) :=
  galRestrict ℤ_[p] ℚ_[p] F (Integers p F)

@[simp] theorem algebraMap_restrict (σ : Gal(F/ℚ_[p])) (x : Integers p F) :
    algebraMap (Integers p F) F (restrict p F σ x) = σ (algebraMap (Integers p F) F x) :=
  algebraMap_galRestrict_apply ℤ_[p] σ x

end Integers

/-- When only the field extension is given, use the composite scalar map. -/
scoped instance (priority := low) baseAlgebra (p : ℕ) [Fact p.Prime] (F : Type*)
    [Field F] [Algebra ℚ_[p] F] : Algebra ℤ_[p] F :=
  Algebra.compHom F (algebraMap ℤ_[p] ℚ_[p])

scoped instance (priority := low) baseTower (p : ℕ) [Fact p.Prime] (F : Type*)
    [Field F] [Algebra ℚ_[p] F] : IsScalarTower ℤ_[p] ℚ_[p] F :=
  .of_algebraMap_eq' rfl

#print axioms isLocalRing_of_finite
#print axioms fraction
#print axioms dedekind
#print axioms localHom
#print axioms discreteValuation
#print axioms complete
#print axioms residueChar
#print axioms algebraMap_restrict
end TorsionFields.Geometry.PadicExtension
