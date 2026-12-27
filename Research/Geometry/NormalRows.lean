import Research.Geometry.NormalRowsBase
import Research.Geometry.AnchorFrame

/-! A common admitted row set for ancestors of a powered terminal point. -/
namespace TorsionFields.Geometry.Model
open AlgebraicGeometry CategoryTheory

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] (Y : Model K)
  [IsProper Y.π] [IsReduced Y.X] {U : Y.X.Opens} [Smooth (U.ι ≫ Y.π)]
  (hsurj : ∀ a, Function.Surjective (Y.geometricEnd K a)) (he : Y.GenericEtaleOn U)
  {x : Y.genericFiber} {m : ℕ} (fix : ∀ a : Id K, Y.geometricEnd K (a ^ m) x = x) (hm : 0 < m)
  {b : Y.NormalPoint x} (hb : PoweredTerminal (Y.normalAction fix) b) (hd : Y.DensePrimeTrees fix b)
  (hU : ∃ z : Y.NormalPoint x, Y.tangentPoint (Y.normalPush z) ∈ U) {d : ℕ} (hdim : Y.dim ≤ ↑d)
include hsurj he hm hb hd hU hdim

/-- Choose the admitted rows before specifying any finite list of required returns. -/
theorem exists_normal_rows : ∃ T : Set (Row K), T ⊆ Y.admitted d ∧ Y.NormalRowAnchors fix b U T := by
  obtain ⟨T, hT⟩ := exists_normalRowAnchors_of_frames hm hb hd hU
    (fun _ ho hP ↦ he.exists_hasRows ho hP)
  exact ⟨T, hT.subset_admitted hm hsurj he hdim, hT⟩

/-- At positive tangent rank the same selection supplies at least one row. -/
theorem exists_normal_rows_nonempty
    (hpos : ∀ P : Y.Pt ℂ, Y.tangentPoint P ∈ U → 0 < Module.finrank ℂ (Y.TangentSpace P)) :
    ∃ T : Set (Row K), T.Nonempty ∧ T ⊆ Y.admitted d ∧ Y.NormalRowAnchors fix b U T := by
  obtain ⟨T, hT, hr⟩ := Y.exists_normal_rows hsurj he fix hm hb hd hU hdim
  exact ⟨T, hr.nonempty hpos, hT, hr⟩

#print axioms exists_normal_rows
#print axioms exists_normal_rows_nonempty
end TorsionFields.Geometry.Model
