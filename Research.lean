import Universal
import Research.Arithmetic
import Research.Compact
import Research.Distribution
import Research.Marks
import Research.ResidueTest
import Research.LocalDynamics
import Research.Ordinary
import Research.Centralizer
import Research.Boundary
import Research.GridCount
import Research.Rank
import Research.Types
import Research.TypeDimension
import Research.ExponentialCM
import Research.IntegralSeparation
import Research.SplitRadicands
import Research.PrimeGrid
import Research.ProperRealization
import Research.InverseDensity
import Research.Orbifold
import Research.TowerLifting
import Research.Geometry
import Research.Combined

/-! `TorsionFields.hilbert12_combined` solves the external combined formulation.
The integer-sampling theorems and geometric classification are independent results.
See `Geometry.exact_proper_fields` for whole periodic fields and
`Geometry.geometric_criterion` for containment without properness. -/
noncomputable section
namespace TorsionFields
open IntermediateField Hilbert12
open scoped Classical TorsionFields.Ray

namespace RayWave.Code
variable (C : Code) {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {x : K}
  (hx : Good x) (A : Budget.Data x) (m : Modulus K)

include hx in
/-- The degree-one prime bound applies simultaneously to every packet in the
finite search. This step uses the critical-line theorem, not the wave itself. -/
theorem shortGroundPlans (h : ℕ) :
    ∃ p : C.GroundPlans A m h, ∀ i, Ground.Short (p i) := by
  have hs (i : Fin (C.groundBound A m h + 1)) :
      ∃ p : Ground.Plan A m (C.packet i.val).k, Ground.Short p := by
    let : NeZero (C.packet i.val).k := ⟨by have := (C.packet i.val).hk; omega⟩
    exact Ground.short_plan hx.2.1 A m _
  exact Classical.axiomOfChoice hs

/-- Signed ray quotient input, the short-prime survey, the integer samples
and the Artin action by multiplication. No extension generator is an input. -/
theorem signed_samples {G : Type} [Group G] [Fintype G]
    (q : RayClass m →* G) (hq : Function.Surjective q) :
    ∃ p : C.GroundPlans A m (Nat.card G), (∀ i, Ground.Short (p i)) ∧
      let t := C.groundSupport q hq p hx
      let a := C.groundPhases q hq p hx
      let Y : ℕ → ℂ := fun n => C.wave (algebraMap K ℂ x) n
      t.card = Nat.card G ∧ ∃ (n : G → ℕ) (b : G → ℕ),
        (∀ g, C.Mark t (a g) (n g)) ∧ (∀ g, C.Multiplier t (a g) (b g)) ∧
        Ray.Output q hq (Y (n 1)) (Y ∘ n) ∧
        (∃ z : Ray.target q, (z : ℂ) = Y (n 1) ∧ CompletelyNormal (Ray.target q) z) ∧
        (∀ u g r, C.Mark t (a g) r → C.Mark t (a (u*g)) (b u * r) ∧
          Y (b u * r) = Y (n (u*g))) ∧
        ∀ (I : PrimeTo m) g, Y (b (q (idealClass m I)) * n g) =
          Y (n (q (idealClass m I) * g)) := by
  obtain ⟨p,hp⟩ := C.shortGroundPlans hx A m (Nat.card G)
  exact ⟨p,hp,C.groundReciprocity hx q hq p⟩

end RayWave.Code

#print axioms RayWave.integer_arguments
#print axioms RayWave.integer_lattice
#print axioms RayWave.Code.signed_samples
#print axioms RayWave.Code.onResidues_action
#print axioms RayWave.Code.distribution
#print axioms RayWave.Code.exact_density
#print axioms RayWave.Concrete.integer_cubic
#print axioms Rigidity.Chart.exists_ordinary_chart
#print axioms Rigidity.Centralizer.character_iff
#print axioms Rigidity.InverseSpectrum.frobenius_inverse_density
#print axioms Rigidity.PrimeGrid.Split.padic_valuation
#print axioms Rigidity.CM.GridCounts.type_orbit_ncard_le
#print axioms Rigidity.CM.GridCounts.exponential_type_bound
#print axioms Rigidity.CM.span_le_iff_eventually_units_kernel
#print axioms Rigidity.CM.IndependentRadicands.exists_sign_change
#print axioms Rigidity.ProperRealization.realization
#print axioms Rigidity.ProperRealization.productPointField_eq
end TorsionFields
