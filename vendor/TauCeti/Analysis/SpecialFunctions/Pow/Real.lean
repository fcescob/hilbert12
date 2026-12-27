/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.Analysis.SpecialFunctions.Pow.Real. -/
module

public import Mathlib

public section

open Filter Topology Asymptotics

namespace Real

/-- The power `x ^ (3 / 2)` is `x * √x` for every real `x`. For `x < 0` both sides vanish: the
square root is `0`, and `x ^ (3 / 2)` has the factor `cos (3 π / 2) = 0`. -/
theorem rpow_three_div_two_eq_mul_sqrt (x : ℝ) : x ^ (3 / 2 : ℝ) = x * √x := by
  rcases le_or_gt 0 x with hx | hx
  · rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add' hx (by norm_num), rpow_one,
      ← sqrt_eq_rpow]
  · rw [sqrt_eq_zero'.mpr hx.le, mul_zero, rpow_def_of_neg hx,
      show 3 / 2 * π = π / 2 + π by ring, cos_add_pi, cos_pi_div_two, neg_zero, mul_zero]

/-- Real powers of consecutive natural powers of a positive base combine into a geometric term:
`(a ^ (n + 1)) ^ B * (a ^ n) ^ C = a ^ B * (a ^ (B + C)) ^ n`. This is the form in which the
contributions of the annuli `a ^ n ≤ r < a ^ (n + 1)` are compared with a geometric series. -/
theorem pow_succ_rpow_mul_pow_rpow {a : ℝ} (ha : 0 < a) (B C : ℝ) (n : ℕ) :
    (a ^ (n + 1)) ^ B * (a ^ n) ^ C = a ^ B * (a ^ (B + C)) ^ n := by
  rw [← rpow_natCast_mul ha.le, ← rpow_natCast_mul ha.le, ← rpow_add ha,
    ← rpow_mul_natCast ha.le, ← rpow_add ha]
  congr 1
  push_cast
  ring

/-- Real powers distribute over a product whose first factor is nonnegative, with no condition on
the second factor: for `t < 0` both sides carry the same factor `cos (z π)`. -/
theorem mul_rpow_of_nonneg_left {a : ℝ} (ha : 0 ≤ a) (t z : ℝ) :
    (a * t) ^ z = a ^ z * t ^ z := by
  rcases ha.eq_or_lt with rfl | ha
  · rcases eq_or_ne z 0 with rfl | hz
    · simp
    · simp [zero_rpow hz]
  · rcases le_or_gt 0 t with ht | ht
    · exact mul_rpow ha.le ht
    · rw [rpow_def_of_neg (mul_neg_of_pos_of_neg ha ht), rpow_def_of_neg ht, rpow_def_of_pos ha,
        log_mul ha.ne' ht.ne, add_mul, exp_add]
      ring

end Real
