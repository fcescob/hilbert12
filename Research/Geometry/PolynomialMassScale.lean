import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Polynomial.UniqueFactorization

noncomputable section
namespace TorsionFields.Geometry.PolynomialMass

open MvPolynomial

section Dilation

variable {ι k S : Type*} [CommSemiring k] [CommSemiring S]

/-- Substitute `tᵢ ↦ f(vᵢ) * z` with the coefficient map induced by `f`. -/
def dilate (f : MvPolynomial ι k →+* S) (z : S) : MvPolynomial ι k →+* S :=
  eval₂Hom (f.comp C) (fun i => f (X i) * z)

private theorem dilate_homogeneous (f : MvPolynomial ι k →+* S) (z : S)
    {n : ℕ} {P : MvPolynomial ι k} (h : P.IsHomogeneous n) :
    dilate f z P = f P * z ^ n := by
  rw [← P.support_sum_monomial_coeff, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [dilate, eval₂Hom_monomial, RingHom.comp_apply, monomial_eq, map_mul,
    Finsupp.prod, Finsupp.prod, map_prod, h.degree_eq_sum_deg_support hd]
  simp only [mul_pow, map_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, mul_assoc]

theorem dilate_eq_sum (f : MvPolynomial ι k →+* S) (z : S) (P : MvPolynomial ι k) :
    dilate f z P = ∑ i ∈ Finset.range (P.totalDegree + 1), f (homogeneousComponent i P) * z ^ i := by
  calc
    _ = dilate f z (∑ i ∈ Finset.range (P.totalDegree + 1), homogeneousComponent i P) :=
      congrArg (dilate f z) (sum_homogeneousComponent P).symm
    _ = _ := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ =>
        dilate_homogeneous f z (homogeneousComponent_isHomogeneous i P)

/-- No cancellation between monomials of maximal total degree: their exponent vectors
are still distinct in the independent variables `v`. -/
theorem topComponent_ne_zero {P : MvPolynomial ι k} (hP : P ≠ 0) :
    homogeneousComponent P.totalDegree P ≠ 0 := by
  obtain ⟨d, hd, he⟩ := Finset.exists_mem_eq_sup P.support (support_nonempty.mpr hP)
    (fun d => d.sum fun _ e => e)
  have hd' : d.degree = P.totalDegree := he.symm
  intro h
  have hc := coeff_homogeneousComponent P.totalDegree P d
  rw [h, ite_eq_left hd'] at hc
  exact mem_support_iff.mp hd hc.symm

/-- The coefficient of `Tⁿ` in `P(Tv)` is the degree-`n` part of `P`. -/
theorem coeff_dilate (P : MvPolynomial ι k) (n : ℕ) :
    (dilate Polynomial.C Polynomial.X P).coeff n = homogeneousComponent n P := by
  rw [dilate_eq_sum, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff]
  split
  · rfl
  · exact (homogeneousComponent_eq_zero n P (by omega)).symm

theorem natDegree_dilate (P : MvPolynomial ι k) :
    (dilate Polynomial.C Polynomial.X P).natDegree = P.totalDegree := by
  by_cases h : P = 0
  · simp [h]
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    exact fun i hi => (coeff_dilate P i).trans (homogeneousComponent_eq_zero i P hi)
  · rw [coeff_dilate]
    exact topComponent_ne_zero h

end Dilation

/-- The polynomial ring `k[v][u]` on the second chart. -/
abbrev InfinityRing (ι k : Type*) [Field k] := Polynomial (MvPolynomial ι k)

abbrev InfinityField (ι k : Type*) [Field k] := FractionRing (InfinityRing ι k)

def u (ι k : Type*) [Field k] : InfinityField ι k :=
  algebraMap (InfinityRing ι k) (InfinityField ι k) Polynomial.X

/-- The substitution `tᵢ ↦ vᵢ / u` in the fraction field of the second chart. -/
def infinityMap (ι k : Type*) [Field k] : MvPolynomial ι k →+* InfinityField ι k :=
  dilate ((algebraMap (InfinityRing ι k) (InfinityField ι k)).comp Polynomial.C) (u ι k)⁻¹

variable {ι k : Type*} [Field k]

theorem infinityMap_X (i : ι) :
    infinityMap ι k (X i) =
      algebraMap (InfinityRing ι k) (InfinityField ι k) (Polynomial.C (X i)) / u ι k := by
  rw [infinityMap, dilate, eval₂Hom_X', RingHom.comp_apply, div_eq_mul_inv]

theorem u_ne_zero : u ι k ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr Polynomial.X_ne_zero

/-- The polynomial obtained by clearing `M` powers of `u` when `M ≥ deg P`. -/
def cleared (P : MvPolynomial ι k) (M : ℕ) : InfinityRing ι k :=
  ∑ i ∈ Finset.range (P.totalDegree + 1),
    Polynomial.C (homogeneousComponent i P) * Polynomial.X ^ (M - i)

theorem cleared_spec {P : MvPolynomial ι k} {M : ℕ} (h : P.totalDegree ≤ M) :
    algebraMap (InfinityRing ι k) (InfinityField ι k) (cleared P M) =
      u ι k ^ M * infinityMap ι k P := by
  rw [cleared, map_sum, infinityMap, dilate_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ M := (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans h
  rw [map_mul, map_pow, RingHom.comp_apply, inv_pow, mul_left_comm (u ι k ^ M),
    ← pow_sub₀ _ u_ne_zero hi']
  rfl

/-- After clearing precisely `deg P` powers, the constant term is the top component. -/
theorem eval_zero_cleared (P : MvPolynomial ι k) :
    (cleared P P.totalDegree).eval 0 = homogeneousComponent P.totalDegree P := by
  rw [cleared, Polynomial.eval_finsetSum,
    Finset.sum_eq_single_of_mem P.totalDegree (by simp)]
  · simp
  · intro i hi hne
    have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    simp [zero_pow (show P.totalDegree - i ≠ 0 by omega)]

theorem infinityMap_injective : Function.Injective (infinityMap ι k) := by
  rw [injective_iff_map_eq_zero]
  intro P h
  by_contra hP
  have he := cleared_spec (P := P) le_rfl
  rw [h, mul_zero, ← map_zero (algebraMap (InfinityRing ι k) (InfinityField ι k))] at he
  have hc := IsFractionRing.injective _ _ he
  apply topComponent_ne_zero hP
  rw [← eval_zero_cleared, hc, Polynomial.eval_zero]

/-- Polynomiality of `u^M P(v/u)` detects total degree exactly. -/
theorem exists_polynomial_iff (P : MvPolynomial ι k) (M : ℕ) :
    (∃ Q : InfinityRing ι k, algebraMap (InfinityRing ι k) (InfinityField ι k) Q =
      u ι k ^ M * infinityMap ι k P) ↔ P.totalDegree ≤ M := by
  refine ⟨?_, fun h => ⟨cleared P M, cleared_spec h⟩⟩
  rintro ⟨Q, hQ⟩
  by_contra! h
  have hP : P ≠ 0 := by
    rintro rfl
    simp at h
  have he : cleared P P.totalDegree = Polynomial.X ^ (P.totalDegree - M) * Q := by
    apply IsFractionRing.injective (InfinityRing ι k) (InfinityField ι k)
    rw [cleared_spec le_rfl, map_mul, map_pow, hQ, ← mul_assoc]
    rw [← u, pow_sub_mul_pow _ h.le]
  apply topComponent_ne_zero hP
  rw [← eval_zero_cleared, he, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    zero_pow (Nat.sub_ne_zero_of_lt h), zero_mul]

/-- In particular the second properness argument need only give integrality. -/
theorem isIntegral_iff_totalDegree_le (P : MvPolynomial ι k) (M : ℕ) :
    IsIntegral (InfinityRing ι k) (u ι k ^ M * infinityMap ι k P) ↔ P.totalDegree ≤ M :=
  IsIntegrallyClosed.isIntegral_iff.trans (exists_polynomial_iff P M)

/-- The change of variables extends to the generic point. -/
def infinityLift (ι k : Type*) [Field k] : FractionRing (MvPolynomial ι k) →+* InfinityField ι k :=
  IsFractionRing.lift infinityMap_injective

theorem infinityLift_algebraMap (P : MvPolynomial ι k) :
    infinityLift ι k (algebraMap _ _ P) = infinityMap ι k P :=
  IsFractionRing.lift_algebraMap infinityMap_injective P

#print axioms natDegree_dilate
#print axioms isIntegral_iff_totalDegree_le
#print axioms infinityLift_algebraMap

end TorsionFields.Geometry.PolynomialMass
