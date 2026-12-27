import Research.Geometry.HeightOneExt
import Research.Geometry.EtaleCriterionPolynomial
import Mathlib.RingTheory.MvPolynomial.Basic

/-! Purity over an open in affine space, by derivations. Reduced fibers in
codimension one force an étale map everywhere, including above closed points. -/
namespace TorsionFields.Geometry
open DerivationFree HeightOneExt EtaleCriterion
open scoped Classical nonZeroDivisors

variable {k σ A B : Type*} [Field k] [CharZero k] [Finite σ]
  [CommRing A] [Algebra (MvPolynomial σ k) A] [Algebra k A] [IsScalarTower k (MvPolynomial σ k) A]
  [CommRing B] [IsDomain B] [IsIntegrallyClosed B] [Algebra A B] [FaithfulSMul A B]
  [Algebra k B] [IsScalarTower k A B] [Module.Finite A B]

/-- The branch-locus criterion for a finite dominant map from a normal integral
variety to a polynomial localization in characteristic zero. It does not
require flatness, even at the points of codimension bigger than one. -/
theorem etale_of_height_one_reduced (S : Submonoid (MvPolynomial σ k)) [IsLocalization S A]
    (hr : ∀ (p : Ideal A) [p.IsPrime], p.height = 1 → IsReduced (p.Fiber B)) : Algebra.Etale A B := by
  have : IsDomain A := Function.Injective.isDomain (algebraMap A B) (FaithfulSMul.algebraMap_injective A B)
  have hs : S ≤ (MvPolynomial σ k)⁰ := by
    intro x hx
    rw [mem_nonZeroDivisors_iff_ne_zero]
    exact fun h => (IsLocalization.map_units A (⟨x,hx⟩ : S)).ne_zero
      ((congrArg (algebraMap (MvPolynomial σ k) A) h).trans (map_zero _))
  have := isIntegrallyClosed_of_isLocalization A S hs
  have := IsLocalization.isNoetherianRing S A inferInstance
  have : CharZero A := Algebra.charZero_of_charZero k A
  obtain ⟨δ,hδ⟩ := Classical.axiomOfChoice fun i : σ =>
    (existsUnique_of_height_one_reduced hr (localizedPDeriv S i)).exists
  exact etale_of_charZero (fun i => localizedPDeriv (A := A) S i)
    (differentialSimple_localizedPDeriv S) δ hδ

#print axioms etale_of_height_one_reduced
end TorsionFields.Geometry
