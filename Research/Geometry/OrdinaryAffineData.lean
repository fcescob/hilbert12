import Research.Geometry.OrdinaryAffineDataBase
import Research.Geometry.OrdinaryAffineFrame
import Research.Geometry.OrdinaryAffinePoint

/-! From a smooth special point to a pair of affine charts and an ordinary
finite-field-valued point in the prescribed open. -/
noncomputable section
namespace TorsionFields.Geometry.Disk
open AlgebraicGeometry CategoryTheory IsLocalRing OrdinaryAffineFrame

variable {p : ℕ} [Fact p.Prime] {X : Scheme.{0}} {π : X ⟶ Spec (.of ℤ_[p])}
  [LocallyOfFiniteType π] {f : X ⟶ X}

/-- The selected point need not be the initial special point `y`; both belong
to the smaller affine. The two charts need not be invariant under `f`. -/
theorem Reduces.exists_ordinaryAffineData_at (h : Reduces π f (p : ℤ_[p]) p)
    {U : X.Opens} {y : X} (hs : (π.stalkMap y).hom.FormallySmooth)
    (hy : y ∈ U) (hyπ : π y = closedPoint ℤ_[p]) :
    ∃ C : OrdinaryAffineData π f, C.V ≤ U ∧ y ∈ C.W := by
  have hp : (p : ℤ_[p]) ∈ (π y).asIdeal := by
    rw [hyπ]
    change (p : ℤ_[p]) ∈ maximalIdeal ℤ_[p]
    rw [PadicInt.maximalIdeal_eq_span_p]
    exact Ideal.subset_span rfl
  obtain ⟨V, hV, hyV, hVU, n, t, ht⟩ := exists_frame hs hy
  have hy' : y ∈ V ⊓ f ⁻¹ᵁ V := ⟨hyV, (f.mem_preimage).mpr (by rwa [h.apply_eq hp])⟩
  obtain ⟨W, hW, hyW, hsub⟩ := exists_isAffineOpen_mem_and_subset hy'
  have le : W ≤ V := fun _ hz ↦ (hsub hz).1
  have maps : W ≤ f ⁻¹ᵁ V := fun _ hz ↦ (hsub hz).2
  let := (coeff π hW).toAlgebra
  let s := fun i ↦ (X.presheaf.map (homOfLE le).op).hom (t i)
  obtain ⟨⟨b, hb⟩, he⟩ := ht W hW le
  obtain ⟨g, hg⟩ := h.exists_appLE_error hV hW le maps t
  have : Algebra.Smooth ℤ_[p] Γ(X,W) := smooth_of_frame π hW s he
  have hnu : ¬ IsUnit (p : Γ(X,W)) := not_isUnit_natCast_of_mem hW hyW hp
  obtain ⟨k, _, _, _, e, hdet⟩ := exists_ordinaryAffinePoint (p := p) hnu s g b hb
  exact ⟨OrdinaryAffineData.mk V W hV hW le maps n t g hg b hb he k e
    (padicInt_eq_toZMod _) hdet, hVU, hyW⟩

theorem Reduces.exists_ordinaryAffineData (h : Reduces π f (p : ℤ_[p]) p)
    (U : X.Opens) [Smooth (U.ι ≫ π)] {y : X} (hy : y ∈ U) (hyπ : π y = closedPoint ℤ_[p]) :
    ∃ C : OrdinaryAffineData π f, C.V ≤ U ∧ y ∈ C.W := by
  obtain ⟨z, rfl⟩ := U.range_ι.ge hy
  apply h.exists_ordinaryAffineData_at _ hy hyπ
  rw [← Scheme.Hom.mem_smoothLocus, ← Scheme.Hom.mem_preimage,
    Scheme.Hom.preimage_smoothLocus_eq, Scheme.Hom.smoothLocus_eq_top]
  exact Set.mem_univ _

#print axioms Reduces.exists_ordinaryAffineData_at
#print axioms Reduces.exists_ordinaryAffineData
end TorsionFields.Geometry.Disk
