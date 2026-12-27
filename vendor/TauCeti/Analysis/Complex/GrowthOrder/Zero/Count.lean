/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.Analysis.Complex.GrowthOrder.Zero.Count. -/
module

public import Mathlib
public import TauCeti.Analysis.Complex.GrowthOrder
public import TauCeti.Analysis.Complex.JensenFormula

public section

open Complex Filter Metric Bornology Topology

open scoped BigOperators

namespace TauCeti

variable {f : ℂ → ℂ} {A B : ℝ}

private theorem OrderLE.eventually_sum_divisor_le_of_nonneg (h : OrderLE f A)
    (hf : Differentiable ℂ f)
    (hfc : analyticOrderAt f 0 ≠ ⊤) (hAB : A < B) (hB : 0 ≤ B) :
    ∃ C > 0, ∀ᶠ R : ℝ in atTop,
      ((∑ᶠ z, MeromorphicOn.divisor f (closedBall 0 R) z : ℤ) : ℝ) ≤ C * R ^ B := by
  obtain ⟨c, _, hb⟩ := (h.isBigO hAB).exists_pos
  obtain ⟨L, _, hL⟩ := Filter.hasBasis_cobounded_norm.mem_iff.mp hb.bound
  let c' : ℝ := max c 1
  have hc' : 0 < c' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let m : ℝ := analyticOrderNatAt f 0
  let a : ℂ := meromorphicTrailingCoeffAt f 0
  have hm : 0 ≤ m := Nat.cast_nonneg _
  let C : ℝ := m + (|Real.log c' - Real.log ‖a‖| + 2 ^ B) / Real.log 2
  refine ⟨C, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (max L 1)] with R hR
  have hR1 : 1 ≤ R := (le_max_right _ _).trans hR
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hRL : L ≤ R := (le_max_left _ _).trans hR
  -- Apply the growth estimate on the outer circle of radius 2R.
  let M : ℝ := c' * Real.exp ((2 * R) ^ B)
  have hM : 1 ≤ M := by
    exact one_le_mul_of_one_le_of_one_le (le_max_right _ _)
      (Real.one_le_exp (Real.rpow_nonneg (by positivity) _))
  have ha : AnalyticOnNhd ℂ f (closedBall 0 (2 * R)) := fun z _ ↦ hf.analyticAt z
  have hfM : ∀ z ∈ sphere (0 : ℂ) (2 * R), ‖f z‖ ≤ M := by
    intro z hz
    have hzR : ‖z‖ = 2 * R := by
      simpa only [mem_sphere_iff_norm, sub_zero] using hz
    have hzL : L ≤ ‖z‖ := by rw [hzR]; linarith
    have hbz : ‖f z‖ ≤ c * Real.exp ((2 * R) ^ B) := by
      simpa only [Set.mem_ofPred_eq, Real.norm_eq_abs, Real.abs_exp, hzR] using hL hzL
    exact hbz.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  -- Jensen bounds the zero count on the inner disk.
  have hj := ha.sum_divisor_le_analyticOrderNatAt_add hR0 (by linarith) hM hfc hfM
  rw [mul_div_cancel_right₀ (2 : ℝ) (ne_of_gt hR0)] at hj
  have hanorm : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr <|
    (hf.analyticAt 0).meromorphicAt.meromorphicTrailingCoeffAt_ne_zero
      (by simpa [(hf.analyticAt 0).meromorphicOrderAt_eq] using hfc)
  have hlogM : Real.log (M / ‖a‖) =
      Real.log c' - Real.log ‖a‖ + (2 * R) ^ B := by
    rw [Real.log_div (by positivity : M ≠ 0) hanorm,
      Real.log_mul hc'.ne' (Real.exp_ne_zero _), Real.log_exp]
    ring
  have hj' : ((∑ᶠ z, MeromorphicOn.divisor f (closedBall 0 R) z : ℤ) : ℝ) ≤
      m + Real.log (M / ‖a‖) / Real.log 2 := by
    refine hj.trans (add_le_add le_rfl (div_le_div_of_nonneg_right ?_ hlog.le))
    exact sub_le_self _ (mul_nonneg hm (Real.log_nonneg (by linarith)))
  -- Absorb the constant logarithmic term into the power bound.
  have hpow : 1 ≤ R ^ B := Real.one_le_rpow hR1 hB
  calc
    _ ≤ m + Real.log (M / ‖a‖) / Real.log 2 := hj'
    _ ≤ m * R ^ B + (|Real.log c' - Real.log ‖a‖| + 2 ^ B) * R ^ B /
        Real.log 2 := by
      apply add_le_add (by nlinarith [mul_le_mul_of_nonneg_left hpow hm])
      apply div_le_div_of_nonneg_right _ hlog.le
      rw [hlogM, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hR0.le]
      have habs := le_abs_self (Real.log c' - Real.log ‖a‖)
      have habsPow := mul_le_mul_of_nonneg_left hpow (abs_nonneg (Real.log c' - Real.log ‖a‖))
      nlinarith
    _ = C * R ^ B := by dsimp [C]; ring

/-- An eventual power bound for the zero count of an entire function of order at most `A`,
valid for every exponent `B > A`, including functions vanishing at the origin. -/
theorem OrderLE.eventually_sum_divisor_le (h : OrderLE f A) (hf : Differentiable ℂ f)
    (hAB : A < B) :
    ∃ C > 0, ∀ᶠ R : ℝ in atTop,
      ((∑ᶠ z, MeromorphicOn.divisor f (closedBall 0 R) z : ℤ) : ℝ) ≤ C * R ^ B := by
  by_cases hzero : f = 0
  · subst f
    refine ⟨1, zero_lt_one, ?_⟩
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    simpa using Real.rpow_nonneg hR B
  have hfc : analyticOrderAt f 0 ≠ ⊤ :=
    (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero 0 (fun z ↦ hf.analyticAt z)).not.mpr hzero
  rcases le_or_gt 0 B with hB | hB
  · exact h.eventually_sum_divisor_le_of_nonneg hf hfc hAB hB
  · have hc := h.isConst hf (hAB.trans hB)
    have heq : f = fun _ : ℂ ↦ f 0 := funext fun z ↦ hc z 0
    refine ⟨1, zero_lt_one, ?_⟩
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    rw [heq]
    simp only [MeromorphicOn.divisor_const, Function.locallyFinsuppWithin.coe_zero, Pi.zero_apply,
      finsum_zero, Int.cast_zero, one_mul]
    exact Real.rpow_nonneg hR B

end TauCeti
