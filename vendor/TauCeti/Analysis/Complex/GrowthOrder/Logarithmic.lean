/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.Analysis.Complex.GrowthOrder.Logarithmic. -/
module

public import Mathlib
public import TauCeti.Analysis.Complex.GrowthOrder

public section

open Real Filter Asymptotics Bornology Topology

namespace TauCeti

/-- A global logarithmic-exponential norm bound implies order at most one. -/
theorem orderLE_one_of_norm_le_exp_mul_log {f : ℂ → ℂ} {C : ℝ}
    (hf : ∀ s, ‖f s‖ ≤ exp (C * (1 + ‖s‖) * log (2 + ‖s‖))) : OrderLE f 1 := by
  rw [orderLE_def]
  intro p hp
  have ho := (Real.isLittleO_add_one_mul_log_add_two_rpow hp).const_mul_left C
  apply IsBigO.of_bound 1
  filter_upwards [tendsto_norm_cobounded_atTop.eventually ho.eventuallyLE] with s hs
  simp only [Real.norm_eq_abs] at hs
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), one_mul]
  apply (hf s).trans
  apply exp_le_exp.mpr
  have hpow : 0 ≤ ‖s‖ ^ p := Real.rpow_nonneg (norm_nonneg _) _
  rw [abs_of_nonneg hpow] at hs
  calc
    C * (1 + ‖s‖) * log (2 + ‖s‖) ≤ |C * ((1 + ‖s‖) * log (2 + ‖s‖))| := by
      simpa only [mul_assoc] using le_abs_self (C * ((1 + ‖s‖) * log (2 + ‖s‖)))
    _ ≤ ‖s‖ ^ p := hs

/-- Every linear factor `s - w` satisfies an explicit logarithmic-exponential norm bound. -/
theorem norm_sub_le_exp_mul_log (w s : ℂ) :
    ‖s - w‖ ≤ exp ((1 + 2 * ‖w‖) * (1 + ‖s‖) * log (2 + ‖s‖)) := by
  have hW := one_half_le_one_add_mul_log_two_add (norm_nonneg s)
  have h1 : 1 + ‖w‖ ≤ exp (2 * ‖w‖ * ((1 + ‖s‖) * log (2 + ‖s‖))) := by
    refine (by linarith [add_one_le_exp ‖w‖] : 1 + ‖w‖ ≤ exp ‖w‖).trans (exp_le_exp.mpr ?_)
    nlinarith [norm_nonneg w]
  calc
    ‖s - w‖ ≤ ‖s‖ + ‖w‖ := norm_sub_le _ _
    _ ≤ (1 + ‖w‖) * (1 + ‖s‖) := by nlinarith [norm_nonneg s, norm_nonneg w]
    _ ≤ exp (2 * ‖w‖ * ((1 + ‖s‖) * log (2 + ‖s‖))) *
          exp ((1 + ‖s‖) * log (2 + ‖s‖)) :=
        mul_le_mul h1 (one_add_le_exp_one_add_mul_log_two_add (norm_nonneg s))
          (by positivity) (exp_pos _).le
    _ = _ := by rw [← exp_add]; ring_nf

/-- A logarithmic-exponential bound on a function into a type with a norm transfers across any
affine substitution `s ↦ a * s + b`. -/
theorem norm_comp_mul_add_le_exp_mul_log {E : Type*} [Norm E] {F : ℂ → E} {C : ℝ}
    (hC : 0 ≤ C) (hF : ∀ z, ‖F z‖ ≤ exp (C * (1 + ‖z‖) * log (2 + ‖z‖))) (a b s : ℂ) :
    ‖F (a * s + b)‖ ≤
      exp ((‖a‖ + ‖b‖ + 2) * (2 * (‖a‖ + ‖b‖ + 2) + 1) * C * (1 + ‖s‖) * log (2 + ‖s‖)) := by
  have ht : ‖a * s + b‖ ≤ (‖a‖ + ‖b‖) * (1 + ‖s‖) := by
    calc ‖a * s + b‖ ≤ ‖a * s‖ + ‖b‖ := norm_add_le _ _
      _ = ‖a‖ * ‖s‖ + ‖b‖ := by rw [norm_mul]
      _ ≤ (‖a‖ + ‖b‖) * (1 + ‖s‖) := by nlinarith [norm_nonneg a, norm_nonneg b, norm_nonneg s]
  have hscale := add_one_mul_log_add_two_le (norm_nonneg s) (norm_nonneg (a * s + b))
    (by positivity : 0 ≤ ‖a‖ + ‖b‖) ht
  refine (hF (a * s + b)).trans (exp_le_exp.mpr ?_)
  have := mul_le_mul_of_nonneg_left hscale hC
  linarith

/-- Existential form of `norm_comp_mul_add_le_exp_mul_log` preserving positivity of the constant. -/
theorem exists_norm_comp_mul_add_le_exp_mul_log {E : Type*} [Norm E] {F : ℂ → E}
    (hF : ∃ C > 0, ∀ z, ‖F z‖ ≤ exp (C * (1 + ‖z‖) * log (2 + ‖z‖))) (a b : ℂ) :
    ∃ C' > 0, ∀ s, ‖F (a * s + b)‖ ≤ exp (C' * (1 + ‖s‖) * log (2 + ‖s‖)) := by
  obtain ⟨C, hC, hb⟩ := hF
  exact ⟨(‖a‖ + ‖b‖ + 2) * (2 * (‖a‖ + ‖b‖ + 2) + 1) * C, by positivity,
    norm_comp_mul_add_le_exp_mul_log hC.le hb a b⟩

/-- A finite linear combination `∑ a i F i s` of values with logarithmic-exponential bounds of
constants at most `K` is bounded by the total mass `∑ ‖a i‖` times the bound with constant
`K`. -/
theorem norm_sum_mul_le_mul_exp_mul_log {ι : Type*} {t : Finset ι} {a : ι → ℂ}
    {F : ι → ℂ → ℂ} {C : ι → ℝ} {K : ℝ} {s : ℂ} (hCK : ∀ i ∈ t, C i ≤ K)
    (hF : ∀ i ∈ t, ‖F i s‖ ≤ exp (C i * (1 + ‖s‖) * log (2 + ‖s‖))) :
    ‖∑ i ∈ t, a i * F i s‖ ≤ (∑ i ∈ t, ‖a i‖) * exp (K * (1 + ‖s‖) * log (2 + ‖s‖)) := by
  rw [Finset.sum_mul]
  refine norm_sum_le_of_le t fun i hi ↦ ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ((hF i hi).trans
    (exp_mul_one_add_mul_log_two_add_le_of_le (hCK i hi) (norm_nonneg s))) (norm_nonneg _)

end TauCeti
