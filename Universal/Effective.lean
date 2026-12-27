import Universal.Arithmetic
import Universal.CutoffTest
import Universal.OrderBound
import Universal.BlockCount

/-! Combine the integer and rational algorithms with exact specialization.
No test involving the target extension or an archimedean approximation occurs
in either stopping condition. -/
namespace TorsionFields.Budget
open Module Hilbert12 Ground IntermediateField
open scoped TorsionFields.Ray

def firstOrder (degree J : ℕ) := orderCut degree J (blockCount J)

theorem firstOrder_iff (K : Type) [Field K] [NumberField K] {J n : ℕ} (hj : 2 ≤ J) :
    firstOrder (finrank ℚ K) J ≤ n ↔ threshold K J < n := by
  rw [firstOrder,blockCount_eq J hj,orderCut_iff K hj]

noncomputable section
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {x : K}
  (A : Data x) {m : Modulus K} {G : Type} [Group G] [Fintype G]
  (q : RayClass m →* G) (hq : Function.Surjective q)

/-- The order computed from `d` and the selected level is exactly the first
natural number strictly greater than the real expression in §6. -/
def sufficientOrder (A : Data x) (m : Modulus K) (h : ℕ) :=
  firstOrder (finrank ℚ K) (level A m h)

omit [Algebra K ℂ] in
lemma level_ge_two (m : Modulus K) (h : ℕ) : 2 ≤ level A m h :=
  (two_le_R h).trans (level_ready A m h).order

omit [Algebra K ℂ] in
theorem order_spec (m : Modulus K) (h : ℕ) {n : ℕ} :
    sufficientOrder A m h ≤ n ↔ threshold K (level A m h) < n :=
  firstOrder_iff K (level_ge_two A m h)

theorem single_order (hx : ‖algebraMap K ℂ x‖ < 1) (hl : Ray.target q ≤ signedField x)
    {n : ℕ} [NeZero n] (hn : sufficientOrder A m (Fintype.card G) ≤ n)
    {z : ℂ} (hz : IsPrimitiveRoot z n) (p : Plan A m n) :
    Ray.Output q hq (F (algebraMap K ℂ x) z) (compute (tables q p) (algebraMap K ℂ x) z) :=
  (Ray.arithmetic q hq A hx hl).single _ (level_ready _ _ _) n ((order_spec A _ _).mp hn) z hz p

theorem mean_order (hx : ‖algebraMap K ℂ x‖ < 1) (hl : Ray.target q ≤ signedField x)
    {n : ℕ} [NeZero n] (hn : level A m (Fintype.card G) ≤ n) (p : Plan A m n) :
    Ray.Output q hq (primitiveMean (algebraMap K ℂ x) n) (computeMean (tables q p) (algebraMap K ℂ x)) :=
  (Ray.arithmetic q hq A hx hl).mean _ (level_ready _ _ _) n hn p

/-- Every abelian subextension comes with an explicit order bound at any
modulus realizing it. Such a modulus always exists by `Ray.cofinal`. -/
theorem arbitrary_target (hx : ‖algebraMap K ℂ x‖ < 1) {L : IntermediateField K ℂ}
    [FiniteDimensional K L] [IsAbelianGalois K L] (hl : L ≤ signedField x) (hm : L ≤ ray m) :
    (∀ n ≥ sufficientOrder A m (finrank K L), ∀ z : ℂ, IsPrimitiveRoot z n →
      TraceConclusion L (F (algebraMap K ℂ x) z)) ∧
    (∀ n [NeZero n], level A m (finrank K L) ≤ n →
      TraceConclusion L (primitiveMean (algebraMap K ℂ x) n)) ∧
    (∀ n ≥ level A m (finrank K L), L ≤ K⟮F (algebraMap K ℂ x) (principal n)⟯) := by
  have hcov := effective_coverage A hx hm ((compatible_iff_le _).mpr hl) (level_ready A _ _)
  have hj := level_ge_two A m (finrank K L)
  exact ⟨fun _ hn _ hz => single_trace hx hj hcov ((order_spec A _ _).mp hn) hz,
    fun _ _ hn => mean_trace hx hj hcov hn,fun _ hn => level_contains hx hj hcov hn⟩

end
end TorsionFields.Budget
