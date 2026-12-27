import Research.Geometry.DiffInverseLocal
import Research.Geometry.FirstOrderBaseChange
import Research.Geometry.ChartTangentSeparateLattice

/-! Return periods do not restrict the levels of the inverse tower. Lift an
inverse point further until its total level is divisible by the period, then
descend fixation by commutativity. -/
noncomputable section
namespace TorsionFields.Geometry.Model
open AlgebraicGeometry CategoryTheory Filter NumberField
open VerticalBranch
open scoped Topology

variable {K E : Type} [Field K] [NumberField K] [Field E] [Algebra K E] [IsAlgClosed E]
  {Y : Model K} [IsProper Y.π] {v : Place K}

/-- Surjectivity on the generic fibre gives preimages of individual points
over any algebraically closed extension, not just of their supports. -/
theorem act_surjective_of_geometricEnd {a : Id K}
    (ha : Function.Surjective (Y.geometricEnd K a)) : Function.Surjective (Y.act (F := E) a) := by
  have : Surjective (Y.geometricEnd E a) :=
    Y.baseEnd_surjective_of_geometricEnd (genericMap K E) ha
  intro Q
  obtain ⟨x, hx⟩ := (Y.geometricEnd E a).surjective (Y.geometricPoint Q)
  obtain ⟨W, _, hw⟩ := Y.exists_act_of_geometricEnd a Q hx
  exact ⟨W, hw⟩

/-- Lift from level `n` to level `r * n`, without changing the root. -/
theorem lift_to_return_level (hsurj : ∀ a, Function.Surjective (Y.geometricEnd K a))
    {r n : ℕ} (hr : 0 < r) {P Q : Y.Pt E} (hQ : Y.act (primeId v ^ n) Q = P) :
    ∃ W : Y.Pt E, Y.act (primeId v ^ (r * n - n)) W = Q ∧
      Y.act ((primeId v ^ r) ^ n) W = P := by
  obtain ⟨W, hW⟩ := act_surjective_of_geometricEnd (hsurj (primeId v ^ (r * n - n))) Q
  refine ⟨W, hW, ?_⟩
  rw [← pow_mul, ← Nat.sub_add_cancel (Nat.le_mul_of_pos_left n hr), pow_add,
    Y.act_mul, hW, hQ]

variable {D : Type} [Field D] [NumberField D] [Algebra K D]
  [IsReduced Y.X] {U : Y.X.Opens} [Smooth (U.ι ≫ Y.π)]

/-- Convergence of the original matrices at one place, in a frame with one
nonresonant return, suffices on the full geometric prime tower. -/
theorem eventually_act_of_nonresonant_tower (P : Y.Pt D) (w : Place D)
    (hsurj : ∀ a, Function.Surjective (Y.geometricEnd K a)) (hU : Y.tangentPoint P ∈ U)
    (hw : w.asIdeal.LiesOver v.asIdeal) (hret : Y.Returns P v)
    {J : Type} [Fintype J] [DecidableEq J] (B : Module.Basis J D (Y.TangentSpace P))
    {b : Y.returnSubmonoid P} {d : J → D}
    (hJ : Y.tangentMatrix P B b = Matrix.diagonal d) (hn : LinearizedJets.Nonresonant d)
    {l : Filter (Y.returnSubmonoid P)}
    (hl : Tendsto (fun a => (Y.tangentMatrix P B a).map (algebraMap D (w.adicCompletion D)))
      l (𝓝 1)) (i : D →ₐ[K] E) {Q : Y.Pt E}
    (hQ : ∃ n : ℕ, Y.act (primeId v ^ n) Q = Y.change i P) :
    ∀ᶠ a in l, Y.act a.val Q = Q := by
  obtain ⟨r, hr, hfix⟩ := hret
  obtain ⟨n, hnQ⟩ := hQ
  obtain ⟨W, hW, hW'⟩ := lift_to_return_level hsurj hr hnQ
  let τ := completionEmbedding (K := K) w
  let C := Y.tangentBasisChange P τ B
  have hC : Y.tangentMatrix (Y.change τ P) C (Y.changeReturn P τ b) =
      Matrix.diagonal (fun k => τ.toRingHom (d k)) := by
    exact (Y.tangentMatrix_change P τ B b).trans (by rw [hJ]; exact ChartTangent.map_diagonal _ _)
  have hl' : Tendsto (fun a => Y.tangentMatrix (Y.change τ P) C (Y.changeReturn P τ a))
      l (𝓝 1) := hl.congr fun a => (Y.tangentMatrix_change P τ B a).symm
  have hf := eventually_act_of_tangentMatrix_at_place P w (hsurj _) hU hw hr hfix C hC
    (hn.map τ.toRingHom) hl' i hW'
  filter_upwards [hf] with a ha
  rw [← hW, Y.act_comm, ha]

#print axioms act_surjective_of_geometricEnd
#print axioms lift_to_return_level
#print axioms eventually_act_of_nonresonant_tower
end TorsionFields.Geometry.Model
