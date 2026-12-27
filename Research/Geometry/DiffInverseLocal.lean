import Research.Geometry.LowerEigenLimitBase
import Research.Geometry.ReducedBaseEnd
import Research.Geometry.InverseJetSchemePoints
import Research.Geometry.JetIntegration

/-! From the completed tangent representation to the actual geometric
inverse tower. The prime power defining the tower need not be the
nonresonant operator, and the geometric points may have any field of values. -/
noncomputable section
namespace TorsionFields.Geometry.Model
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter NumberField IsLocalRing
open ReturnComparison Disk VerticalBranch
open scoped Topology

variable {K D E : Type} [Field K] [NumberField K] [Field D] [NumberField D] [Algebra K D]
  [Field E] [Algebra K E] {Y : Model K} [IsProper Y.π] [IsReduced Y.X]
  {U : Y.X.Opens} [Smooth (U.ι ≫ Y.π)] {v : Place K} {r : ℕ}
  (P : Y.Pt D) (w : Place D)
local notation "F" => w.adicCompletion D
local notation "Z" => Y.change (completionEmbedding w) P

/-- Convergence along any filter of returns, in a nonresonant frame at a
single completion over `v`, fixes each specified geometric inverse point. -/
theorem eventually_act_of_tangentMatrix_at_place
    (hsurj : Function.Surjective (Y.geometricEnd K (primeId v ^ r)))
    (hU : Y.tangentPoint P ∈ U) (hw : w.asIdeal.LiesOver v.asIdeal)
    (hr : 0 < r) (hfix : Y.act (primeId v ^ r) P = P)
    {J : Type} [Fintype J] [DecidableEq J] (B : Module.Basis J F (Y.TangentSpace Z))
    {b : Y.returnSubmonoid Z} {d : J → F}
    (hJ : Y.tangentMatrix Z B b = Matrix.diagonal d) (hn : LinearizedJets.Nonresonant d)
    {l : Filter (Y.returnSubmonoid P)}
    (hl : Tendsto (fun a => Y.tangentMatrix Z B (Y.changeReturn P (completionEmbedding w) a))
      l (𝓝 1)) (i : D →ₐ[K] E) {Q : Y.Pt E} {n : ℕ}
    (hQ : Y.act ((primeId v ^ r) ^ n) Q = Y.change i P) :
    ∀ᶠ a in l, Y.act a.val Q = Q := by
  let g := completionBase (K := K) w
  let τ := completionEmbedding (K := K) w
  have hU' : Y.tangentPoint Z ∈ U := by rwa [Y.tangentPoint_change]
  obtain ⟨z, hz, hZ, hzret⟩ := Y.exists_completion_section P w
  have hzfix : z ≫ Y.baseEnd g (primeId v ^ r) = z := by
    apply hzret
    rw [← Y.change_act, hfix]
  have := adicCompletionIntegers_complete w
  have := adicCompletionIntegers_finite_residue w
  have := Y.pullback_reduced_of_genericMap g F (completionBase_generic w)
  have := Y.baseEnd_surjective_of_geometricEnd g hsurj
  have hj := Y.jetsTendstoId_of_tangentMatrix_along w Z B U (Y.changeReturn P τ)
    hU' hz hZ hJ hn hl
  exact eventually_act_of_jets_on_geometric_inverse (a := fun a : Y.returnSubmonoid P => a.val)
    (e := τ.toRingHom) (completionBase_center w hw) hr hz hzfix hZ rfl
    (fun a => fixed_reduction (Y.integralJetSection_fixed Z hz hZ (Y.changeReturn P τ a)) rfl)
    hj hQ

#print axioms eventually_act_of_tangentMatrix_at_place
end TorsionFields.Geometry.Model
