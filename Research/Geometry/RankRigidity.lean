import Research.Geometry.RankInterpolation
import Research.Geometry.RankBox
import Research.Geometry.RankHeight
import Research.Geometry.RankLow

/-! Multiplicative independence versus local generation. The same nonzero
minor is estimated in the number field and in its chosen p-adic embedding. -/
namespace TorsionFields.Geometry.RankTest
open Filter
open scoped Classical

/-- An algebraic array of sufficiently many jointly independent rows cannot
lie in a group of principal local units with one generator missing. -/
theorem not_inRank {D : Type} [Field D] [NumberField D] {n k p : ℕ} [Fact p.Prime]
    (ι : D →+* ℚ_[p]) {x : Fin (tests n) → Fin n → D} (h : Independent x) (hk : k < n) :
    ¬ InRank ι x k := by
  intro hr
  obtain ⟨C,hC⟩ := minor_height (p := p) ι x
  obtain ⟨s,hbox,hs,hlarge⟩ := (h.no_zero_box.and ((eventually_ge_atTop 2).and
    (eventually_gt_atTop (2*C*(n+1))))).exists
  obtain ⟨u,hu⟩ := exists_nonzero_minor x hbox
  have hd : 0 < degree n s := pow_pos (show 0 < s by omega) _
  have hw : 0 < width n s := Nat.succ_pos _
  exact (order_gap hk hs hlarge).not_ge (hC hd hw u hu _ (minor_low hr (precision n s) u))

#print axioms not_inRank
end TorsionFields.Geometry.RankTest
