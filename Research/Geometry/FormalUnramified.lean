import Research.Geometry.SmoothCompletionSeries
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.MvPowerSeries.Derivative
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.RingTheory.RingHom.Unramified

/-! The Jacobian of a power-series endomorphism that is formally unramified
away from a principal divisor is itself a divisor of a power of its equation. -/
namespace TorsionFields.Geometry.FormalUnramified
open IsLocalRing MvPowerSeries

section Residue
variable {A R : Type*} [CommRing A] [CommRing R]

/-- The differentials of `R/A` vanish after localization at `J`. Consequently
any derivation to a domain over `R/J` killing the image of `A` is zero. -/
theorem residue_derivation_eq_zero (f : A →+* R) (J : Ideal R) [J.IsPrime]
    (hu : (Localization.localRingHom (J.comap f) J f rfl).FormallyUnramified)
    {K : Type*} [CommRing K] [IsDomain K] [Algebra R K]
    (hk : RingHom.ker (algebraMap R K) = J)
    (d : R → K) (hadd : ∀ a b, d (a + b) = d a + d b)
    (hmul : ∀ a b, d (a * b) = algebraMap R K a * d b + algebraMap R K b * d a)
    (hf : ∀ a, d (f a) = 0) (r : R) : d r = 0 := by
  let := f.toAlgebra
  let := ((algebraMap R K).comp f).toAlgebra
  have : IsScalarTower A R K := .of_algebraMap_eq' rfl
  let D : Derivation A R K := Derivation.mk'
    { toFun := d
      map_add' := hadd
      map_smul' := by
        intro a b
        rw [Algebra.smul_def, RingHom.id_apply, Algebra.smul_def]
        change d (f a * b) = algebraMap R K (f a) * d b
        rw [hmul, hf, mul_zero, add_zero] }
    (by
      intro a b
      rw [Algebra.smul_def, Algebra.smul_def]
      exact hmul a b)
  let B := Localization.AtPrime J
  let C := Localization.AtPrime (J.comap f)
  let : Algebra C B := (Localization.localRingHom (J.comap f) J f rfl).toAlgebra
  have : IsScalarTower A C B := .of_algebraMap_eq
    fun a ↦ (Localization.localRingHom_to_map _ J f rfl a).symm
  have : Algebra.FormallyUnramified C B := hu
  have : Algebra.FormallyUnramified A B := .comp A C B
  obtain ⟨s, hs, hd⟩ := (IsLocalizedModule.subsingleton_iff J.primeCompl
    (KaehlerDifferential.map A A R B)).mp (inferInstance : Subsingleton Ω[B⁄A])
      (KaehlerDifferential.D A R r)
  have he := congrArg D.liftKaehlerDifferential hd
  rw [map_smul, Derivation.liftKaehlerDifferential_comp_D, map_zero, Algebra.smul_def] at he
  exact (mul_eq_zero.mp he).resolve_left (fun h ↦ hs (hk ▸ RingHom.mem_ker.mpr h))
end Residue

variable {ι O : Type*} [Fintype ι] [CommRing O] [IsLocalRing O]
local notation "S" => MvPowerSeries ι O

omit [Fintype ι] in
/-- No continuity assumption on a coefficient-preserving endomorphism is needed:
if `f(Xᵢ)` had invertible constant term `c`, then `c-Xᵢ` would be a unit sent
to a series of zero constant term. -/
private theorem map_X_mem (f : S →ₐ[O] S) (i : ι) : f (X i) ∈ maximalIdeal S := by
  rw [mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_constantCoeff]
  intro h
  let c := constantCoeff (f (X i))
  have hu : IsUnit (C c - (X i : S)) := isUnit_iff_constantCoeff.mpr (by
    rw [map_sub, constantCoeff_C, constantCoeff_X, sub_zero]
    exact h)
  have hv := isUnit_iff_constantCoeff.mp (hu.map f)
  rw [map_sub, show f (C c) = C c from f.commutes c, map_sub, constantCoeff_C,
    show c = constantCoeff (f (X i)) from rfl, sub_self] at hv
  exact not_isUnit_zero hv

variable [IsNoetherianRing O]

/-- A twisted derivation vanishing on coefficients and variables gains an
arbitrary power of the maximal ideal by repeated splitting at the constant term. -/
private theorem twisted_derivation_zero (f : S →ₐ[O] S) (d : S → S)
    (hadd : ∀ x y, d (x + y) = d x + d y)
    (hmul : ∀ x y, d (x * y) = f x * d y + f y * d x)
    (hc : ∀ a, d (C a) = 0) (hx : ∀ i, d (X i) = 0) (g : S) : d g = 0 := by
  let δ := AddMonoidHom.mk' d hadd
  rw [← Ideal.mem_bot, ← Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal S)
    (maximalIdeal.isMaximal S).ne_top]
  refine (Submodule.mem_iInf _).mpr fun n ↦ ?_
  induction n generalizing g with
  | zero => rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
  | succ n ih =>
    have ht : g - C (constantCoeff g) ∈ Ideal.span (Set.range X) :=
      Disk.mem_span_X_of_constantCoeff_zero (by rw [map_sub, constantCoeff_C, sub_self])
    obtain ⟨a, ha⟩ := Ideal.mem_span_range_iff_exists_fun.mp ht
    have he : d g = ∑ i, d (a i * X i) := by
      change δ g = ∑ i, δ (a i * X i)
      rw [← map_sum, ha, map_sub, show δ (C (constantCoeff g)) = 0 from hc _, sub_zero]
    rw [he, pow_succ']
    apply Ideal.sum_mem
    intro i _
    rw [hmul, hx, mul_zero, zero_add]
    exact Ideal.mul_mem_mul (map_X_mem f i) (ih _)

/-- Chain rule in the complete ring, before passage to any residue field. -/
theorem pderiv_algHom (f : S →ₐ[O] S) (j : ι) (g : S) :
    pderiv j (f g) = ∑ i, f (pderiv i g) * pderiv j (f (X i)) := by
  let d (x : S) := pderiv j (f x) - ∑ i, f (pderiv i x) * pderiv j (f (X i))
  apply sub_eq_zero.mp
  refine twisted_derivation_zero f d ?_ ?_ ?_ ?_ g
  · intro x y
    simp only [d, map_add, add_mul, Finset.sum_add_distrib, add_sub_add_comm]
  · intro x y
    simp only [d, map_mul, Derivation.leibniz, smul_eq_mul, map_add, add_mul,
      mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, mul_sub, add_sub_add_comm]
  · intro a
    simp [d, show f (C a) = C a from f.commutes a]
  · intro i
    unfold d
    rw [Finset.sum_eq_single i, pderiv_X_self, map_one, one_mul, sub_self]
    · intro k _ hki
      rw [pderiv_X_of_ne hki.symm, map_zero, zero_mul]
    · simp

/-- Chain rule in the substitution notation. -/
theorem pderiv_substAlgHom {F : ι → S} (hF : HasSubst F) (j : ι) (g : S) :
    pderiv j (substAlgHom hF g) = ∑ i, substAlgHom hF (pderiv i g) * pderiv j (F i) := by
  simpa only [substAlgHom_X] using pderiv_algHom (substAlgHom hF) j g

variable [DecidableEq ι]

/-- Singularity of the formal Jacobian at `J` would produce a nonzero
residue-field derivation vanishing on the image of `f`. -/
theorem det_notMem_of_formallyUnramified (f : S →ₐ[O] S) (J : Ideal S) [J.IsPrime]
    (hu : (Localization.localRingHom (J.comap f.toRingHom) J f.toRingHom rfl).FormallyUnramified) :
    (Matrix.of fun i j ↦ pderiv j (f (X i))).det ∉ J := by
  let ρ := algebraMap S J.ResidueField
  let M := Matrix.of fun i j ↦ pderiv j (f (X i))
  intro h
  have hdet : (ρ.mapMatrix M).det = 0 := by
    rw [← RingHom.map_det]
    exact Ideal.algebraMap_residueField_eq_zero.mpr h
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let d (x : S) := ∑ j, ρ (pderiv j x) * v j
  have hX (i) : d (f (X i)) = 0 := congrFun hMv i
  have hf (x : S) : d (f x) = 0 := by
    simp only [d, fun j ↦ pderiv_algHom f j x, map_sum, map_mul, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i _
    rw [← Finset.mul_sum]
    exact mul_eq_zero_of_right _ (hX i)
  have hd : ∀ r, d r = 0 := by
    refine residue_derivation_eq_zero f.toRingHom J hu (Ideal.ker_algebraMap_residueField J)
      d ?_ ?_ hf
    · intro x y
      simp only [d, map_add, add_mul, Finset.sum_add_distrib]
    · intro x y
      simp only [d, ρ, Derivation.leibniz, smul_eq_mul, map_add, map_mul, add_mul,
        mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
  apply hv
  funext i
  have hi := hd (X i)
  unfold d at hi
  rw [Finset.sum_eq_single i, pderiv_X_self, map_one, one_mul] at hi
  · exact hi
  · intro j _ hji
    rw [pderiv_X_of_ne hji.symm, map_zero, zero_mul]
  · simp

/-- It suffices to be formally unramified prime by prime off `a`. The exponent
comes from the radical of the determinant ideal, with no bound assumed. -/
theorem det_dvd_pow_of_formallyUnramified (f : S →ₐ[O] S) (a : S)
    (hu : ∀ (J : Ideal S) [J.IsPrime], a ∉ J →
      (Localization.localRingHom (J.comap f.toRingHom) J f.toRingHom rfl).FormallyUnramified) :
    ∃ n : ℕ, (Matrix.of fun i j ↦ pderiv j (f (X i))).det ∣ a ^ n := by
  simp only [← Ideal.mem_span_singleton, ← Ideal.mem_radical_iff]
  rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
  rintro J ⟨hJ, hprime⟩
  by_contra ha
  exact det_notMem_of_formallyUnramified f J (hu J ha) ((Ideal.span_singleton_le_iff_mem J).mp hJ)

theorem det_subst_dvd_pow {F : ι → S} (hF : HasSubst F) (a : S)
    (hu : ∀ (J : Ideal S) [J.IsPrime], a ∉ J →
      let f := (substAlgHom (R := O) hF).toRingHom
      (Localization.localRingHom (J.comap f) J f rfl).FormallyUnramified) :
    ∃ n : ℕ, (Matrix.of fun i j ↦ pderiv j (F i)).det ∣ a ^ n := by
  simpa only [substAlgHom_X] using det_dvd_pow_of_formallyUnramified (substAlgHom hF) a hu

#print axioms residue_derivation_eq_zero
#print axioms pderiv_algHom
#print axioms pderiv_substAlgHom
#print axioms det_notMem_of_formallyUnramified
#print axioms det_dvd_pow_of_formallyUnramified
#print axioms det_subst_dvd_pow
end TorsionFields.Geometry.FormalUnramified
