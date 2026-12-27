import Research.Geometry.WeiConsequences

/-! The integral test in terms of the full comparison field, including the
cyclotomic sign in the no-CM case. -/
noncomputable section
namespace TorsionFields.Geometry
open NumberField IntermediateField
open scoped Classical

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {d g : ℕ}

/-- Even in the case where the full and real cyclotomic fields differ, adjoining
the missing sign costs no additional dimension. -/
theorem comparison_dimension_iff (hd : 0 < d) :
    Realizes d (comparisonField K) ↔ rowLattice (rowsAt K d) = rowLattice (allRows K) := by
  refine ⟨fun h => (realizes_contains_iff hd).mp ⟨_,h,rowFields_le_comparisonField⟩,fun h => ?_⟩
  exact ((realizes_all_iff hd).mpr h).sup ((realizes_cyclotomic K).mono hd)

theorem comparison_contains_iff (hd : 0 < d) :
    (∃ L : IntermediateField K ℂ, Realizes d L ∧ comparisonField K ≤ L) ↔
    Realizes d (comparisonField K) := by
  refine ⟨fun ⟨L,h,hL⟩ => (comparison_dimension_iff hd).mpr ?_,fun h => ⟨_,h,le_rfl⟩⟩
  exact (realizes_contains_iff hd).mp ⟨L,h,rowFields_le_comparisonField.trans hL⟩

/-- The lower bound is for arbitrary proper schemes, not just those in the
construction. At the threshold the entire transfer field is attained. -/
theorem sharp_cm_dimension (hg : 0 < g) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : IsCMField F),
      Module.finrank ℚ F = 2*g ∧ ∀ (_ : Algebra F ℂ),
        Realizes (2^(g-1)) (Wei.field F) ∧ ∀ d : ℕ,
        ((∃ L : IntermediateField F ℂ, Realizes d L ∧ ¬ FiniteOver L (fullCyclotomic F)) ↔
          2^(g-1) ≤ d) := by
  obtain ⟨F,_,_,_,hd,h⟩ := geometric_exponential_threshold hg
  exact ⟨F,inferInstance,inferInstance,inferInstance,hd,fun i =>
    ⟨Wei.realizes_at_threshold hg hd,(h i).2⟩⟩

#print axioms comparison_dimension_iff
#print axioms comparison_contains_iff
#print axioms sharp_cm_dimension
end TorsionFields.Geometry
