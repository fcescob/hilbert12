import Research.Geometry.ComparisonArithmetic
import Research.Geometry.OpenContainment
import Research.Geometry.ExactProper
import Mathlib.Tactic.TFAE

/-! The two readings of geometric containment agree. Allowing nonproper
models and all finite orbits does not enlarge the class of subfields. -/
noncomputable section
namespace TorsionFields.Geometry
open AlgebraicGeometry IntermediateField
open scoped Classical

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {L : IntermediateField K ℂ}

/-- Containment in the periodic field of a *single* finite-type model. -/
def LambdaGeometric (L : IntermediateField K ℂ) : Prop := ∃ Y : Model K, L ≤ Y.periodicField

/-- Exact realization of a finite enlargement, including the comparison
field itself. This is stronger than the subfield assertion. -/
theorem realizes_comparison_extension (hL : L ≤ KAb K) (hle : comparisonField K ≤ L)
    (hf : FiniteOver L (comparisonField K)) :
    ∃ Y : Model K, IsProper Y.π ∧ 1 ≤ Y.dim ∧ Y.periodicField = L ∧ Y.finiteField = L := by
  have : Nonempty (Row K) := ⟨Set.univ⟩
  obtain ⟨Y,hY,hpos,_,h⟩ := (classified_of_comparisonField hL hle hf).realizes Nat.card_pos
  exact ⟨Y,hY,hpos,h,Y.periodicField_eq_finiteField.symm.trans h⟩

theorem exists_proper_compositum (hL : L ≤ KAb K) (hf : FiniteOver L (comparisonField K)) :
    ∃ Y : Model K, IsProper Y.π ∧ 1 ≤ Y.dim ∧ Y.periodicField = L ⊔ comparisonField K ∧
      Y.finiteField = L ⊔ comparisonField K := by
  obtain ⟨H,_,_,he⟩ := hf.factor hL comparisonField_le_KAb
  exact realizes_comparison_extension (sup_le hL comparisonField_le_KAb) le_sup_right
    (FiniteOver.of_le_sup H he.le)

theorem geometric_iff_finiteOver (hL : L ≤ KAb K) :
    LambdaGeometric L ↔ FiniteOver L (comparisonField K) := by
  constructor
  · rintro ⟨Y,hY⟩
    exact (finiteOver_comparison_iff hL).mpr
      (Y.finiteField_finiteOver_allRows.mono (hY.trans Y.periodicField_le_finiteField))
  · intro h
    obtain ⟨Y,_,_,he,_⟩ := exists_proper_compositum hL h
    exact ⟨Y,he.symm ▸ le_sup_left⟩

theorem geometric_iff_finiteOrbit : LambdaGeometric L ↔ ∃ Y : Model K, L ≤ Y.finiteField := by
  refine ⟨fun ⟨Y,h⟩ => ⟨Y,h.trans Y.periodicField_le_finiteField⟩,?_⟩
  rintro ⟨Y,hY⟩
  have hL := hY.trans Y.finiteField_le_KAb
  exact (geometric_iff_finiteOver hL).mpr
    ((finiteOver_comparison_iff hL).mpr (Y.finiteField_finiteOver_allRows.mono hY))

/-- The nonproper comparison theorem. The reciprocity image in the third
condition is taken on the whole extension. -/
theorem geometric_criterion (K : Type) [Field K] [NumberField K] [Algebra K ℂ] :
    comparisonField K ≤ unitFixed K ∧ FiniteOver (unitFixed K) (comparisonField K) ∧
    (∀ (L : IntermediateField K ℂ) (hL : L ≤ KAb K), List.TFAE [
      LambdaGeometric L,
      ∃ Y : Model K, L ≤ Y.finiteField,
      Finite ((unitTorus K).map (recKOn hL)),
      FiniteOver L (unitFixed K),
      FiniteOver L (comparisonField K)]) ∧
    ∀ L : IntermediateField K ℂ, L ≤ KAb K → comparisonField K ≤ L →
      FiniteOver L (comparisonField K) →
      ∃ Y : Model K, IsProper Y.π ∧ 1 ≤ Y.dim ∧ Y.periodicField = L ∧ Y.finiteField = L := by
  refine ⟨comparisonField_le_unitFixed,unitFixed_finiteOver_comparisonField,?_,
    fun _ => realizes_comparison_extension⟩
  intro L hL
  tfae_have 1 ↔ 2 := geometric_iff_finiteOrbit
  tfae_have 1 ↔ 5 := geometric_iff_finiteOver hL
  tfae_have 3 ↔ 4 := finite_unitTorus_iff hL
  tfae_have 4 ↔ 5 := finiteOver_unitFixed_iff hL
  tfae_finish

#print axioms realizes_comparison_extension
#print axioms exists_proper_compositum
#print axioms geometric_iff_finiteOrbit
#print axioms geometric_criterion
end TorsionFields.Geometry
