import Universal.Five
import Universal.BlockCount

noncomputable section
namespace TorsionFields.Five
open Finset
open scoped Classical

theorem card_l1_two (n : ℕ) : Nat.card {f : Fin n → ℤ // ∑ i, (f i).natAbs ≤ 2} =
    1 + 2*n*(n+1) := by
  rw [card_l1_ball, l1BallCount_eq_sum n 2 2 (min_le_right ..)]
  have h : n.choose 2 * 2 = n * (n - 1) := by simpa using Nat.choose_succ_right_eq n 1
  norm_num [sum_range_succ]
  cases n with
  | zero => decide
  | succ n =>
    rw [Nat.succ_sub_one] at h
    nlinarith

theorem budget_five_iff (n : ℕ) : 100 * 5^3 * n ≤ 8^5 ↔ n ≤ 2 := by omega

theorem card_block_five : Fintype.card (Block 5) = 4060 := by
  rw [← blockCount_eq 5 (by decide)]
  simp only [blockCount, l1BallCount, Nat.choose_eq_fast_choose]
  decide

theorem num_eq_zero_of_lt_five {k : ℕ} (hk : k < 5) (p : Block k)
    (i : Fin (k+1)) (j : Fin p.m) : p.num i j = 0 := by
  have hlo : 2 ≤ k := p.lo.trans p.hi
  have hb : 8^k < 100*k^3 := by interval_cases k <;> decide
  have hsum : (∑ a, ∑ b, (p.num a b).natAbs) = 0 := by
    by_contra hn
    exact hb.not_ge ((Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hn)).trans p.budget)
  have hi := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hsum i (mem_univ _)
  exact Int.natAbs_eq_zero.mp
    ((sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hi j (mem_univ _))

theorem R_of_lt_five {k : ℕ} (hk : k < 5) (p : Block k) (X : ℂ) (a : ZMod p.m) :
    p.R X 1 a = 1 := by
  simp [Block.R, Hilbert12.Circular.R, Block.root, Block.arg, Block.eval, num_eq_zero_of_lt_five hk]

theorem C_of_lt_five {k : ℕ} (hk : k < 5) (p : Block k) (X : ℂ) : p.C X 1 = 1 := by
  have hm : (p.m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  simp [Block.C, R_of_lt_five hk, ZMod.card, hm]

theorem B_of_lt_five {k : ℕ} (hlo : 2 ≤ k) (hk : k < 5) (X : ℂ) :
    B k X 1 = 1 + Complex.I := by
  have hc : (Fintype.card (Block k) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos hlo).ne'
  simp [B, bit_one, C_of_lt_five hk, hc]

theorem phase_of_lt_five {k : ℕ} (hk : k < 5) (p : Block k) (X : ℂ) (σ : RingAut ℂ) :
    p.phase X σ = 1 := by
  change σ (p.R X 1 (cyc p.m σ)⁻¹.val) / p.R X 1 1 = 1
  rw [R_of_lt_five hk, R_of_lt_five hk, map_one, div_one]

theorem W_principal_five : W (principal 5) 5 = 25 := by
  have prod5 {q : ℂ} (hq : IsPrimitiveRoot q 5) : (∏ j ∈ Ico 1 5, (1 - q^j)) = 5 := by
    rw [prod_Ico_eq_prod_range]
    rw [show (5 : ℂ) = 4 + 1 by norm_num]
    simpa [Nat.add_comm 1] using IsPrimitiveRoot.prod_one_sub_pow_eq_order (n := 4) hq
  rw [W, prod_mul_distrib]
  simp only [← inv_pow, prod5 (principal_primitive 5), prod5 (principal_primitive 5).inv]
  norm_num

end TorsionFields.Five
