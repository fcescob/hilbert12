/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics. -/
module

public import Mathlib
public import TauCeti.Analysis.Asymptotics.Lemmas
public import TauCeti.Analysis.SpecialFunctions.Log.TwoAdd

public section

open Filter Real

open scoped Topology

open Asymptotics Bornology

namespace TauCeti

variable {E : Type*} [SeminormedAddCommGroup E]

/-- For `a < b`, the real power `x ^ a` is `o(x ^ b)` as `x → ∞`. -/
theorem isLittleO_rpow_rpow_atTop {a b : ℝ} (hab : a < b) :
    (fun x : ℝ ↦ x ^ a) =o[atTop] fun x ↦ x ^ b := by
  refine (isLittleO_iff_tendsto' ?_).mpr ((tendsto_rpow_neg_atTop (sub_pos.2 hab)).congr' ?_)
  · filter_upwards [eventually_gt_atTop 0] with x hx h
    exact absurd h (Real.rpow_pos_of_pos hx b).ne'
  · filter_upwards [eventually_gt_atTop 0] with x hx
    rw [← Real.rpow_sub hx, neg_sub]

/-- For `a < b`, `‖s‖ ^ a` is `o(‖s‖ ^ b)` as `‖s‖ → ∞`. -/
theorem isLittleO_norm_rpow_norm_rpow_cobounded {a b : ℝ} (hab : a < b) :
    (fun s : E ↦ ‖s‖ ^ a) =o[cobounded E] fun s ↦ ‖s‖ ^ b :=
  (isLittleO_rpow_rpow_atTop hab).comp_tendsto tendsto_norm_cobounded_atTop

/-- `√‖s‖` is `o(s)` as `‖s‖ → ∞`. -/
theorem isLittleO_sqrt_norm_id_cobounded : (fun s : E ↦ √‖s‖) =o[cobounded E] fun s ↦ s := by
  refine isLittleO_norm_right.mp ?_
  refine (isLittleO_norm_rpow_norm_rpow_cobounded (E := E) (show (1 / 2 : ℝ) < 1 by norm_num)).congr
    (fun s ↦ (Real.sqrt_eq_rpow _).symm) fun s ↦ Real.rpow_one _

end TauCeti

namespace Real

/-- The logarithm of an affine function is `O(log x)` at infinity: `log (a + b * x) = O(log x)`
as `x → ∞`, for all real `a` and `b`. -/
theorem isBigO_log_add_mul_log_atTop (a b : ℝ) :
    (fun x : ℝ ↦ log (a + b * x)) =O[atTop] log := by
  rcases eq_or_ne b 0 with rfl | hb
  · simpa using (isLittleO_const_log_atTop (c := log a)).isBigO
  have hshift : (fun x : ℝ ↦ log (x + a / b)) =O[atTop] log :=
    (IsEquivalent.log ((IsEquivalent.refl (u := fun x : ℝ ↦ x)).add_const_of_norm_tendsto_atTop
      (c := a / b) tendsto_norm_atTop_atTop) tendsto_id).isBigO
  refine (((isBigO_log_const_mul_log_atTop b).comp_tendsto
    (tendsto_atTop_add_const_right atTop (a / b) tendsto_id)).trans hshift).congr_left fun x ↦ ?_
  simp only [Function.comp_apply, id_eq, mul_add, mul_div_cancel₀ a hb, add_comm]

/-- The Mellin growth scale `(1+r) log (2+r)` is negligible compared with every power above one. -/
theorem isLittleO_add_one_mul_log_add_two_rpow {p : ℝ} (hp : 1 < p) :
    (fun r : ℝ ↦ (1 + r) * log (2 + r)) =o[atTop] fun r ↦ r ^ p := by
  have hlin : (fun r : ℝ ↦ 1 + r) =O[atTop] fun r ↦ r := by
    apply IsBigO.of_bound 2
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]
    linarith
  have hlog : (fun r : ℝ ↦ log (2 + r)) =O[atTop] log := by
    simpa using isBigO_log_add_mul_log_atTop 2 1
  refine (hlin.mul_isLittleO (hlog.trans_isLittleO
    (isLittleO_log_rpow_atTop (sub_pos.mpr hp)))).congr' .rfl ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  calc
    r * r ^ (p - 1) = r ^ (1 + (p - 1)) := by rw [rpow_add hr, rpow_one]
    _ = r ^ p := by congr 1; ring
/-- The logarithmic growth scale is stable under nonnegative affine majorants. -/
theorem add_one_mul_log_add_two_le {r t A : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t)
    (hA : 0 ≤ A) (htA : t ≤ A * (1 + r)) :
    (1 + t) * log (2 + t) ≤ (A + 2) * (2 * (A + 2) + 1) * (1 + r) * log (2 + r) := by
  let M := A + 2
  have hM : 0 < M := by dsimp [M]; positivity
  have hL := one_half_le_log_two_add hr
  have h1 : 1 + t ≤ M * (1 + r) := by dsimp [M]; nlinarith
  have h2 : 2 + t ≤ M * (2 + r) := by dsimp [M]; nlinarith
  have hlog : log (2 + t) ≤ log M + log (2 + r) := by
    rw [← log_mul hM.ne' (by positivity : 2 + r ≠ 0)]
    exact log_le_log (by positivity) h2
  have hlogM : log M ≤ M := (log_le_sub_one_of_pos hM).trans (by linarith)
  have hlog' : log (2 + t) ≤ (2 * M + 1) * log (2 + r) := by
    nlinarith [mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ 2 * M)]
  calc
    _ ≤ (M * (1 + r)) * ((2 * M + 1) * log (2 + r)) :=
      mul_le_mul h1 hlog' (log_nonneg (by linarith)) (by positivity)
    _ = _ := by dsimp [M]; ring

end Real
