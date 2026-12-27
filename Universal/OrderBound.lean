import Universal.Projection

/-! The cutoff on the order itself is an integer; it can be used without a
comparison in ℝ or any rounding of a real analytic quantity. -/
namespace TorsionFields.Budget
open Module

def orderCut (degree level count : ℕ) : ℕ :=
  (24 * degree * (level * count)^level * (2*level^2).factorial)^4 + 1

variable {K : Type} [Field K] [NumberField K]

theorem orderCut_iff (K : Type) [Field K] [NumberField K] {J n : ℕ} (hJ : 2 ≤ J) :
    orderCut (finrank ℚ K) J (Fintype.card (Block J)) ≤ n ↔ threshold K J < n := by
  have hcard := card_pos hJ
  have hfact := Nat.factorial_pos (2*J^2)
  have he : threshold K J =
      (((24 * finrank ℚ K * (J * Fintype.card (Block J))^J * (2*J^2).factorial)^4:ℕ) : ℝ) := by
    rw [threshold,margin,d,Hilbert12.TorsionSeparation.factorialCoeff]
    push_cast
    congr 1
    field_simp
    ring
  rw [orderCut,Nat.succ_le_iff,he,Nat.cast_lt]

end TorsionFields.Budget
