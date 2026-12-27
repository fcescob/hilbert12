import Research.Geometry.ArithmeticDimension
import Research.Geometry.BranchMassChart
import Research.Geometry.CMMarkingLevels
import Research.Geometry.ChartTangentIntegral
import Research.Geometry.DividedDetDifferentials
import Research.Geometry.DividedDetPBasis
import Research.Geometry.DyadicExample
import Research.Geometry.PolynomialMass
import Research.Geometry.ProperGraphSections
import Research.Geometry.SmoothCompletionJets
import Research.Geometry.UnitSpectrum

/-! Exact proper fields, geometric containment, and the sharp CM dimension
threshold. `exact_proper_fields` uses all local regular functions and arbitrary
proper flat models. `geometric_criterion` allows all separated finite-type flat
models, and `maximal_abelian_iff_rank_zero` treats the full abelian closure. -/
namespace TorsionFields.Geometry
open AlgebraicGeometry IntermediateField

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]

theorem proper_periodicity (Y : Model K) [IsProper Y.π] (P : Y.Pt ℂ) :
    Y.Periodic P ↔ Y.FiniteOrbit P :=
  ⟨Y.periodic_finiteOrbit,fun h => Y.finiteOrbit_periodic (Y.defined_of_finiteOrbit h) h⟩

/-- Specifying just one prime return, after an arbitrary ideal translate,
recovers exactly the Deligne–Ribet periodic locus on a proper model. -/
theorem periodic_iff_eventual_return (Y : Model K) [IsProper Y.π] (P : Y.Pt ℂ) (v : Place K) :
    Y.Periodic P ↔ ∃ n : ℕ, Y.Returns (Y.act (primeId v ^ n) P) v := by
  rw [proper_periodicity]
  refine ⟨fun h => Y.finiteOrbit_tail h v, ?_⟩
  rintro ⟨n,hn⟩
  exact (Y.finiteOrbit_act_iff _ _).mp (Y.finiteOrbit_of_returns hn)

theorem periodic_iff_terminal_preimage (Y : Model K) [IsProper Y.π] (P : Y.Pt ℂ) :
    Y.Periodic P ↔ ∃ a : Id K, Y.Terminal (Y.act a P) := by
  rw [proper_periodicity]
  refine ⟨Y.finiteOrbit_reaches_terminal, ?_⟩
  rintro ⟨a,ha⟩
  exact (Y.finiteOrbit_act_iff _ _).mp ha.2.1

#print axioms proper_periodicity
#print axioms periodic_iff_eventual_return
#print axioms periodic_iff_terminal_preimage
#print axioms zero_dimensional
#print axioms norm_field
#print axioms Model.finite_terminal
#print axioms Model.stableSubsystem_periodicField
#print axioms Model.finite_over_stable_iff
#print axioms Disk.jets_of_fixing_finiteField
#print axioms Model.Cancels.finiteOver_iff
#print axioms realizes_of_classified_no_cm
#print axioms CMReflex.mem_diagonal_iff
#print axioms CMModel.exists_good_model
#print axioms CMModel.Wild.frobeniusAt_descEnd
#print axioms RankTest.ray_character_monomial
#print axioms Model.agree_on_finite_tower
#print axioms Model.finite_powered_branch
#print axioms Model.exists_uniform_model_open
#print axioms Model.dense_finiteOrbit
#print axioms Model.exists_normal_anchor_square
#print axioms Model.SplitChart.jacobian_prime_eq_p_smul
#print axioms Model.SplitChart.Diagonal.not_sq_dvd_value_prime
#print axioms Model.eventually_act_of_jets_on_geometric_inverse
#print axioms Model.eigenbasis_of_towerTests
#print axioms Model.exists_allowed_of_splitCharts
#print axioms Model.jetsTendstoId_of_tangentMatrix
#print axioms Model.rowFields_le_of_recurring
#print axioms CMModel.GoodModel.special_centralizer
#print axioms CMModel.existsUnique_linear_extension
#print axioms CMModel.hasInvariantAffineCover
#print axioms CMModel.exists_comparisons
#print axioms CMModel.word_list
#print axioms CMModel.exists_formula
#print axioms CMModel.HasFormula.frobenius
#print axioms CMModel.HasFormula.periodicField
#print axioms HalfRow.proper_model
#print axioms Classified.realizes
#print axioms integral_test
#print axioms exponential_threshold
#print axioms Model.controlled_of_surjective
#print axioms Model.finiteOver_stable
#print axioms Model.classified
#print axioms exact_proper_fields
#print axioms realizes_all_iff_contains
#print axioms geometric_exponential_threshold
#print axioms Model.OpenChart.exists_convergent_ray
#print axioms RankTest.matrix_signedRay_kernel
#print axioms KernelResidue.eventually_pairs
#print axioms Model.universal_kernel
#print axioms Model.finiteField_finiteOver_allRows
#print axioms UnitSpectrum.unitTorus_iff
#print axioms geometric_criterion
#print axioms realizes_comparison_extension
#print axioms Model.missing_cyclic_layers
#print axioms maximal_abelian_iff_rank_zero
#print axioms Wei.comparison_formula
#print axioms Wei.field_eq_adjacent
#print axioms Wei.not_geometric_real_abelian
#print axioms comparison_dimension_iff
#print axioms sharp_cm_dimension
#print axioms HalfRow.exists_marked_tower
#print axioms CMModel.HasFormula.fixes_level_iff_unique
#print axioms Dyadic.open_counterexample
end TorsionFields.Geometry
