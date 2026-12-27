import Research.Geometry.GeometricCriterion
import Research.Geometry.MissingDirectionWeights
import Research.Geometry.SplitComponentsTensor

/-! In unit rank zero every character belongs to the saturated lattice. -/
noncomputable section
namespace TorsionFields.Geometry
open AlgebraicGeometry NumberField IntermediateField TorsionFields.Rigidity.CM
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

theorem unitTorus_eq_bot_of_rank_zero (h : NumberField.Units.rank K = 0) :
    unitTorus K = ⊥ := by
  have := (Missing.units_rank_eq_zero_iff_finite K).mp h
  let i : Emb K := IsAlgClosed.lift
  have hw : Pi.single i (1 : ℤ) ∈ rowLattice (allRows K) := by
    rw [Missing.rowLattice_allRows_eq_top]; exact Submodule.mem_top
  rw [Subgroup.eq_bot_iff_forall]
  intro u hu
  refine Prod.ext hu.2 ?_
  have he (v : Place ℚ) : component K v u = 1 := by
    have ht := localKernel_weight hu.1 hw v
    change character (fun j => atEmbedding v j (component K v u)) (Pi.single i (1 : ℤ)) = 1 at ht
    rw [character,Fintype.prod_eq_single i,Pi.single_eq_same,zpow_one] at ht
    · apply SplitComponents.pushUnit_injective (A := v.adicCompletion ℚ) i
      rw [map_one]
      exact ht
    · intro k hk
      rw [Pi.single_eq_of_ne hk,zpow_zero]
  apply RestrictedProduct.ext
  intro w
  exact (component_eq_one_iff_above _).mp (he (finitePlaceBelow (K := ℚ) w)) ⟨w,rfl⟩

variable [Algebra K ℂ]

theorem unitFixed_eq_KAb_of_rank_zero (h : NumberField.Units.rank K = 0) : unitFixed K = KAb K := by
  rw [unitFixed,unitTorus_eq_bot_of_rank_zero h,Subgroup.map_bot,fixedField_bot,lift_top]

/-- The maximal abelian extension itself, not just each finite subfield. -/
theorem maximal_abelian_of_rank_zero (h : NumberField.Units.rank K = 0) :
    ∃ Y : Model K, IsProper Y.π ∧ 1 ≤ Y.dim ∧ Y.periodicField = KAb K ∧ Y.finiteField = KAb K := by
  apply realizes_comparison_extension le_rfl comparisonField_le_KAb
  rw [← unitFixed_eq_KAb_of_rank_zero h]
  exact unitFixed_finiteOver_comparisonField

#print axioms unitTorus_eq_bot_of_rank_zero
#print axioms maximal_abelian_of_rank_zero
end TorsionFields.Geometry
