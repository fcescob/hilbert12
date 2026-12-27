import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Norm.Transitivity

noncomputable section
namespace TorsionFields.Geometry.PolynomialMass

open Polynomial

variable {R K m : Type*} [CommRing R] [Fintype m] [DecidableEq m]

/-- Cayley–Hamilton over `R` applies before mapping the entries into a larger ring. -/
theorem isIntegral_matrix_of_entries {S : Type*} [CommRing S] [Algebra R S]
    {A : Matrix m m S} (h : ∀ i j, ∃ r : R, algebraMap R S r = A i j) :
    IsIntegral R A := by
  choose a ha using h
  let B : Matrix m m R := Matrix.of a
  have he : (Algebra.ofId R S).mapMatrix B = A := Matrix.ext fun i j => ha i j
  rw [← he]
  exact B.isIntegral.map _

/-- Polynomial entries of a multiplication matrix suffice for integrality of its element. -/
theorem isIntegral_of_leftMulMatrix_entries {S L : Type*} [CommRing S] [Ring L]
    [Algebra R S] [Algebra R L] [Algebra S L] [IsScalarTower R S L]
    (b : Module.Basis m S L) {x : L}
    (h : ∀ i j, ∃ r : R, algebraMap R S r = Algebra.leftMulMatrix b x i j) :
    IsIntegral R x := by
  apply (isIntegral_algHom_iff ((Algebra.leftMulMatrix b).restrictScalars R)
    (Algebra.leftMulMatrix_injective b)).mp
  exact isIntegral_matrix_of_entries h

variable [Field K] [Algebra R K]

/-- A monic annihilator of an element also annihilates each spectral value. -/
theorem isIntegral_of_mem_spectrum {A : Type*} [Ring A] [Algebra R A] [Algebra K A]
    [IsScalarTower R K A] {a : A} (ha : IsIntegral R a) {x : K} (hx : x ∈ spectrum K a) :
    IsIntegral R x := by
  obtain ⟨p, hp, he⟩ := ha
  refine ⟨p, hp, ?_⟩
  have hs := spectrum.subset_polynomial_aeval a (p.map (algebraMap R K))
    (Set.mem_image_of_mem _ hx)
  rw [aeval_map_algebraMap, aeval_def, he, spectrum.mem_iff, sub_zero, eval_map] at hs
  by_contra hn
  exact hs ((isUnit_iff_ne_zero.mpr hn).map (algebraMap K A))

/-- Integrality of the matrix as a single element suffices: the individual entries need
not be integral. Over an algebraic closure, its determinant is a product of spectral values. -/
theorem isIntegral_det {A : Matrix m m K} (h : IsIntegral R A) : IsIntegral R A.det := by
  rw [← isIntegral_algebraMap_iff (B := AlgebraicClosure K), RingHom.map_det,
    Matrix.det_eq_prod_roots_charpoly]
  apply IsIntegral.multiset_prod
  intro x hx
  have hA := h.map (IsScalarTower.toAlgHom R K (AlgebraicClosure K)).mapMatrix
  exact isIntegral_of_mem_spectrum hA (Matrix.mem_spectrum_of_isRoot_charpoly
    (mem_roots'.mp hx).2)

/-- The extension need not be a field: the same assertion works for any finite algebra,
including a possibly disconnected generic fibre. -/
theorem isIntegral_norm (K : Type*) [Field K] [Algebra R K] {L : Type*} [Ring L]
    [Algebra R L] [Algebra K L] [IsScalarTower R K L] [Module.Finite K L]
    {x : L} (h : IsIntegral R x) : IsIntegral R (Algebra.norm K x) := by
  rw [Algebra.norm_eq_matrix_det (Module.finBasis K L)]
  exact isIntegral_det (h.map (Algebra.leftMulMatrix _))

theorem exists_norm_of_isIntegral (K : Type*) [Field K] [Algebra R K]
    [IsFractionRing R K] [IsIntegrallyClosed R] {L : Type*} [Ring L]
    [Algebra R L] [Algebra K L] [IsScalarTower R K L] [Module.Finite K L]
    {x : L} (h : IsIntegral R x) : ∃ r : R, algebraMap R K r = Algebra.norm K x :=
  IsIntegrallyClosed.isIntegral_iff.mp (isIntegral_norm K h)

#print axioms isIntegral_of_leftMulMatrix_entries
#print axioms isIntegral_det
#print axioms exists_norm_of_isIntegral

end TorsionFields.Geometry.PolynomialMass
