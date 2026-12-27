import Research.Geometry.BranchMassChart
import Research.Geometry.BranchNormalized
import Research.Geometry.CMAffineCover
import Research.Geometry.CMConjugate
import Research.Geometry.CMNeron
import Research.Geometry.CMNormValuations
import Research.Geometry.CMReduction
import Research.Geometry.CMSpreadLineFrobenius
import Research.Geometry.CMSpreadLineGood
import Research.Geometry.Dimension
import Research.Geometry.DiskEvaluation
import Research.Geometry.DividedDetDifferentials
import Research.Geometry.DividedDetPBasis
import Research.Geometry.LinearizedJets
import Research.Geometry.LubinCoordinatesCentralizer
import Research.Geometry.PolynomialMass
import Research.Geometry.PrimeOneFrob
import Research.Geometry.ProperGraphSections
import Research.Geometry.SmoothCompletionJets
import Research.Geometry.SmoothParametersDimension
import Research.Geometry.TangentDiskLimit
import Research.Geometry.TowerSemisimple
import Research.Geometry.Transient
import Research.Geometry.UniformChart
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
#print axioms Model.eigenbasis_of_towerTests
#print axioms CMModel.GoodModel.special_centralizer
#print axioms CMModel.existsUnique_linear_extension
#print axioms CMModel.hasInvariantAffineCover
#print axioms integral_test
#print axioms exponential_threshold
end TorsionFields.Geometry
