import Research.Geometry.PolynomialMassDet
import Research.Geometry.PolynomialMassScale
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.Basic

noncomputable section
namespace TorsionFields.Geometry.PolynomialMass

open scoped TensorProduct

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Multiplication matrices commute with base change, including the scalar used to
clear denominators on the second chart. -/
theorem leftMulMatrix_tmul {K F L : Type*} [CommRing K] [CommRing F] [CommRing L]
    [Algebra K F] [Algebra K L] (b : Module.Basis m K L) (a : F) (x : L) :
    Algebra.leftMulMatrix (b.baseChange F) (a ⊗ₜ[K] x) =
      a • (algebraMap K F).mapMatrix (Algebra.leftMulMatrix b x) := by
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul, Module.Basis.baseChange_apply,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, Module.Basis.baseChange_repr_tmul,
    Matrix.smul_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
    Algebra.leftMulMatrix_eq_repr_mul, Algebra.smul_def, smul_eq_mul, mul_comm]

abbrev AffineField (ι k : Type*) [Field k] := FractionRing (MvPolynomial ι k)

/-- Scalar extension along the generic substitution `tᵢ = vᵢ/u`. -/
scoped instance infinityAlgebra (ι k : Type*) [Field k] :
    Algebra (AffineField ι k) (InfinityField ι k) := (infinityLift ι k).toAlgebra

variable {ι k : Type*} [Field k]

/-- The two integrality statements for an `n × n` matrix give a polynomial determinant
of degree at most `n M`. Neither statement assumes anything about its entries. -/
theorem exists_det_polynomial {A : Matrix m m (AffineField ι k)} {M : ℕ}
    (h₀ : IsIntegral (MvPolynomial ι k) A)
    (hinf : IsIntegral (InfinityRing ι k)
      (u ι k ^ M • (infinityLift ι k).mapMatrix A)) :
    ∃ P : MvPolynomial ι k, algebraMap _ (AffineField ι k) P = A.det ∧
      P.totalDegree ≤ Fintype.card m * M := by
  obtain ⟨P, hP⟩ := IsIntegrallyClosed.isIntegral_iff.mp (isIntegral_det h₀)
  refine ⟨P, hP, (isIntegral_iff_totalDegree_le _ _).mp ?_⟩
  have hd := isIntegral_det hinf
  rw [Matrix.det_smul, ← RingHom.map_det, ← hP, infinityLift_algebraMap,
    ← pow_mul, Nat.mul_comm M] at hd
  exact hd

variable {L : Type*} [CommRing L] [Algebra (AffineField ι k) L]

/-- A common degree bound for polynomial entries gives integrality after scaling,
without any choice of a component of the generic algebra. -/
theorem isIntegral_tmul_of_entries (b : Module.Basis m (AffineField ι k) L)
    {x : L} {M : ℕ} (h : ∀ i j, ∃ P : MvPolynomial ι k,
      algebraMap _ (AffineField ι k) P = Algebra.leftMulMatrix b x i j ∧ P.totalDegree ≤ M) :
    IsIntegral (InfinityRing ι k) ((u ι k ^ M) ⊗ₜ[AffineField ι k] x) := by
  apply isIntegral_of_leftMulMatrix_entries (b.baseChange (InfinityField ι k))
  intro i j
  obtain ⟨P, he, hd⟩ := h i j
  rw [leftMulMatrix_tmul, Matrix.smul_apply, smul_eq_mul, RingHom.mapMatrix_apply,
    Matrix.map_apply, ← he]
  change ∃ Q : InfinityRing ι k, algebraMap _ (InfinityField ι k) Q =
    u ι k ^ M * infinityLift ι k (algebraMap _ _ P)
  rw [infinityLift_algebraMap]
  exact (exists_polynomial_iff P M).mpr hd

variable [Algebra (MvPolynomial ι k) L] [IsScalarTower (MvPolynomial ι k) (AffineField ι k) L]
  [Module.Finite (AffineField ι k) L]

/-- Two applications of integrality, on `k[t]` and on `k[v][u]`. The extension is an
arbitrary finite commutative algebra, not necessarily a field or even reduced. -/
theorem exists_norm_polynomial {x : L} {M : ℕ}
    (h₀ : IsIntegral (MvPolynomial ι k) x)
    (hinf : IsIntegral (InfinityRing ι k) ((u ι k ^ M) ⊗ₜ[AffineField ι k] x)) :
    ∃ P : MvPolynomial ι k, algebraMap _ (AffineField ι k) P = Algebra.norm (AffineField ι k) x ∧
      P.totalDegree ≤ Module.finrank (AffineField ι k) L * M := by
  let b := Module.finBasis (AffineField ι k) L
  have hA := h₀.map (Algebra.leftMulMatrix b)
  have hB := hinf.map (Algebra.leftMulMatrix (b.baseChange (InfinityField ι k)))
  rw [leftMulMatrix_tmul] at hB
  obtain ⟨P, he, hd⟩ := exists_det_polynomial (M := M) hA hB
  rw [Fintype.card_fin] at hd
  exact ⟨P, he.trans (Algebra.norm_eq_matrix_det b x).symm, hd⟩

/-- The polynomial mass bound for the divided determinant `h`. In the generic finite
algebra, being a unit expresses nonvanishing on every factor. -/
theorem norm_mass {r : MvPolynomial ι k} {h : L} {p C : ℕ} (hr : r ≠ 0) (hh : IsUnit h)
    (h₀ : IsIntegral (MvPolynomial ι k) (algebraMap _ L r ^ (p + 1) * h))
    (hinf : IsIntegral (InfinityRing ι k) (((u ι k ^ C) ^ (p + 1)) ⊗ₜ[AffineField ι k]
      (algebraMap _ L r ^ (p + 1) * h))) :
    ∃ P : MvPolynomial ι k, P ≠ 0 ∧
      algebraMap _ (AffineField ι k) P =
        algebraMap _ (AffineField ι k) r ^ (Module.finrank (AffineField ι k) L * (p + 1)) *
          Algebra.norm (AffineField ι k) h ∧
      P.totalDegree ≤ C * Module.finrank (AffineField ι k) L * (p + 1) := by
  rw [← pow_mul] at hinf
  obtain ⟨P, he, hd⟩ := exists_norm_polynomial h₀ hinf
  rw [IsScalarTower.algebraMap_apply _ (AffineField ι k) L r, map_mul, map_pow,
    Algebra.norm_algebraMap, ← pow_mul] at he
  refine ⟨P, ?_, he, ?_⟩
  · intro hP
    rw [hP, map_zero] at he
    exact (mul_ne_zero (pow_ne_zero _ ((map_ne_zero_iff _
      (IsFractionRing.injective _ (AffineField ι k))).mpr hr))
        (hh.map (Algebra.norm (AffineField ι k))).ne_zero) he.symm
  · rwa [Nat.mul_comm C, Nat.mul_assoc]

#print axioms exists_det_polynomial
#print axioms isIntegral_tmul_of_entries
#print axioms exists_norm_polynomial
#print axioms norm_mass

end TorsionFields.Geometry.PolynomialMass
