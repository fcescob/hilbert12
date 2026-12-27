import Research.Geometry.BranchMassChart
import Research.Geometry.CMAffineCover
import Research.Geometry.CMCorrects
import Research.Geometry.CMNormDivisor
import Research.Geometry.CMWord
import Research.Geometry.ChartBasisChange
import Research.Geometry.ChartTangentIntegral
import Research.Geometry.ChartTangentSeparateGlobal
import Research.Geometry.ComponentPowers
import Research.Geometry.Dimension
import Research.Geometry.DividedDetDifferentials
import Research.Geometry.DividedDetPBasis
import Research.Geometry.ExceptionalNormalLocus
import Research.Geometry.FiniteOrbitDense
import Research.Geometry.InverseJetSchemePoints
import Research.Geometry.LinearizedJets
import Research.Geometry.MovingWeight
import Research.Geometry.NormalAnchor
import Research.Geometry.PolynomialMass
import Research.Geometry.ProperGraphSections
import Research.Geometry.SmoothCompletionJets
import Research.Geometry.SplitChartExistence
import Research.Geometry.SplitChartUnramifiedUnit
import Research.Geometry.TowerInjectiveJets
import Research.Geometry.TowerSemisimple
import Research.Geometry.Transient
import Research.Geometry.UniformModelOpen
import Research.Geometry.WildFrobenius

/-! Scheme-theoretic results for the exact periodic-field problem. The target
`ExactProperFields` uses all local regular functions and arbitrary proper flat
models, with no smoothness hypothesis on the model or its fibers. -/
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
#print axioms CMModel.GoodModel.special_centralizer
#print axioms CMModel.existsUnique_linear_extension
#print axioms CMModel.hasInvariantAffineCover
#print axioms CMModel.exists_comparisons
#print axioms CMModel.word_list
#print axioms integral_test
#print axioms exponential_threshold
end TorsionFields.Geometry
