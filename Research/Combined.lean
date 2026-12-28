import Research.Combined.EntireRecipe
import Research.Combined.ClassicalCM

/-! The combined analytic and arithmetic formulation of 16 November 2026. The target
and the recipe language are external to this development. The verification script loads
the locked target over Mathlib alone before it replays the proof. -/
noncomputable section
namespace TorsionFields
open Hilbert12

/-- One recipe per embedded field, for all signed moduli; the same ray fields satisfy
both the conductor-discriminant catalogue and the literal classical specializations. -/
theorem hilbert12_combined : Hilbert12.Hilbert12Combined := by
  apply Hilbert12Combined.iff_nyll_recipes.mpr
  intro K _ _
  by_cases h : ImaginaryQuadratic K
  · obtain ⟨hc,hb⟩ := Combined.classical_cm h (cft K)
    exact ⟨CM.cmFramedRecipe K,CM.cmFramedFunctions K,CM.cmFramedSpecializations h,hc,hb⟩
  · obtain ⟨R,F,S,hs⟩ := Combined.entire_recipe K
    exact ⟨R,F,S,hs,fun hK => (h hK).elim⟩

#print axioms hilbert12_combined
end TorsionFields
