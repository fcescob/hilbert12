import Universal.Forms

noncomputable section
open Finset Complex
open scoped Classical
namespace TorsionFields

variable {k : ℕ}

theorem norm_arg (p : Block k) {X : ℂ} (hx : ‖X‖ < 1) (v : (ZMod p.m)ˣ) :
    ‖p.arg X v‖ ≤ 1 / (100 * (k : ℝ)^3) := by
  have hk : 2 ≤ k := p.lo.trans p.hi
  have hζ : ‖principal p.m‖ = 1 :=
    norm_eq_one_of_pow_eq_one (principal_primitive p.m).pow_eq_one (NeZero.ne _)
  unfold Block.arg Block.eval
  rw [norm_div, norm_pow, Complex.norm_ofNat]
  refine le_trans (b := (∑ i, ∑ j, ((p.num i j).natAbs : ℝ)) / 8^k) ?_ ?_
  · apply div_le_div_of_nonneg_right _ (by positivity)
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
    rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, hζ, one_pow, one_pow, mul_one,
      Complex.norm_intCast, Nat.cast_natAbs, Int.cast_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg _) hx.le)
  · rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
    exact_mod_cast p.budget

theorem bit_one : bit 1 = I := by
  rw [bit, show -I * (1 - 2 * 1) = I by ring, log_I,
    show ((Real.pi : ℂ) / 2 * I + I * Real.pi / 2) / 2 = Real.pi / 2 * I by ring,
    exp_pi_div_two_mul_I]

theorem bit_zero : bit 0 = 1 := by
  rw [bit, show -I * (1 - 2 * 0) = -I by ring, log_neg_I,
    show (-((Real.pi : ℂ) / 2) * I + I * Real.pi / 2) / 2 = 0 by ring, exp_zero]

end TorsionFields
