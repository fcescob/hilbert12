/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.Analysis.MellinTransform. -/
module

public import Mathlib
public import TauCeti.Analysis.MellinTransform.Basic
public import TauCeti.MeasureTheory.Measure.Haar.MultHaar

public section

open Complex MeasureTheory Set

open scoped Real

namespace TauCeti

/-- For `c > 0` the Mellin transform of `t ↦ e^(-c t)` converges on `0 < Re z`. -/
theorem mellinConvergent_exp_neg_mul {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : 0 < z.re) :
    MellinConvergent (fun t : ℝ ↦ (Real.exp (-(c * t)) : ℂ)) z := by
  refine (MellinConvergent.comp_mul_left (f := fun t : ℝ ↦ (Real.exp (-t) : ℂ)) hc).mpr ?_
  exact (GammaIntegral_convergent hz).congr_fun (fun t _ ↦ mul_comm _ _) measurableSet_Ioi

/-- For `c > 0` and `0 < Re z`, `t ↦ t ^ z * exp (-c t)` is integrable against `dt / t`. -/
theorem integrable_multHaar_cpow_mul_exp_neg_mul {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : 0 < z.re) :
    Integrable (fun t : ℝ ↦ (t : ℂ) ^ z * (Real.exp (-(c * t)) : ℂ)) multHaar := by
  simpa only [smul_eq_mul] using integrable_multHaar_cpow_smul_iff.mpr
    (mellinConvergent_exp_neg_mul hc hz)

/-- For `c ≥ 0` and `0 < Re z`, `∫ t ^ z exp (-c t) dt / t = c ^ (-z) * Γ(z)`. When `c = 0`,
`t ↦ t ^ z` is not integrable against `dt / t` and both sides vanish. -/
theorem integral_multHaar_cpow_mul_exp_neg_mul {c : ℝ} (hc : 0 ≤ c) {z : ℂ} (hz : 0 < z.re) :
    ∫ t : ℝ, (t : ℂ) ^ z * (Real.exp (-(c * t)) : ℂ) ∂multHaar =
      (c : ℂ) ^ (-z) * Gamma z := by
  rcases hc.eq_or_lt with rfl | hc'
  · have hz0 : -z ≠ 0 := neg_ne_zero.mpr fun h ↦ by simp [h] at hz
    simp [integral_multHaar_cpow_eq_zero, zero_cpow hz0]
  · have h := integral_multHaar_cpow_smul (fun t : ℝ ↦ (Real.exp (-(c * t)) : ℂ)) z
    simp only [smul_eq_mul, mellin, ofReal_exp, ofReal_neg, ofReal_mul c] at h ⊢
    rw [h, integral_cpow_mul_exp_neg_mul_Ioi hz hc', one_div, inv_cpow_ofReal_nonneg hc'.le,
      ← cpow_neg]

/-- For `a ≠ 0` and `0 < Re z`, `t ↦ t ^ (z / 2) * exp (-π a² t)` is integrable against `dt / t`. -/
theorem integrable_multHaar_cpow_div_two_mul_exp_neg_pi_mul_sq {a : ℝ} (ha : a ≠ 0) {z : ℂ}
    (hz : 0 < z.re) :
    Integrable (fun t : ℝ ↦ (t : ℂ) ^ (z / 2) * (Real.exp (-(π * a ^ 2 * t)) : ℂ)) multHaar :=
  integrable_multHaar_cpow_mul_exp_neg_mul (by positivity) (by rw [div_ofNat_re]; exact half_pos hz)

/-- For `a : ℝ` and `0 < Re z`, `∫ t ^ (z / 2) exp (-π a² t) dt / t = Γ_ℝ(z) * |a| ^ (-z)`.
When `a = 0`, `t ↦ t ^ (z / 2)` is not integrable against `dt / t` and both sides vanish. -/
theorem integral_multHaar_cpow_div_two_mul_exp_neg_pi_mul_sq (a : ℝ) {z : ℂ} (hz : 0 < z.re) :
    ∫ t : ℝ, (t : ℂ) ^ (z / 2) * (Real.exp (-(π * a ^ 2 * t)) : ℂ) ∂multHaar =
      Gammaℝ z * ((|a| : ℝ) : ℂ) ^ (-z) := by
  have hz2 : 0 < (z / 2).re := by rw [div_ofNat_re]; exact half_pos hz
  rw [integral_multHaar_cpow_mul_exp_neg_mul (by positivity) hz2, ← sq_abs a, ofReal_mul,
    Complex.ofReal_mul_cpow Real.pi_pos.le, ofReal_pow, ofReal_pow_cpow (abs_nonneg a), Gammaℝ_def,
    neg_div, Nat.cast_ofNat, mul_neg, mul_div_cancel₀ _ two_ne_zero]
  ring

end TauCeti

namespace HasMellin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Dilation of the Mellin variable preserves convergence and multiplies the transform by
`a^(-s)`. -/
theorem comp_mul_right {f : ℝ → E} {s : ℂ} {m : E} (h : HasMellin f s m)
    {a : ℝ} (ha : 0 < a) : HasMellin (fun t ↦ f (t * a)) s ((a : ℂ) ^ (-s) • m) := by
  constructor
  · simpa only [mul_comm] using (MellinConvergent.comp_mul_left (f := f) (s := s) ha).mpr h.1
  · rw [mellin_comp_mul_right f s ha, h.2]

/-- Replacing `f(t)` by `c • f(t / a)` for positive `a` preserves Mellin convergence
and multiplies the transform at `s` by `c * a^s`. -/
theorem const_smul_comp_div {f : ℝ → E} {s : ℂ} {m : E} (h : HasMellin f s m)
    (c : ℂ) {a : ℝ} (ha : 0 < a) :
    HasMellin (fun t ↦ c • f (t / a)) s ((c * (a : ℂ) ^ s) • m) := by
  have hd := h.comp_mul_right (inv_pos.mpr ha)
  have hc := hasMellin_const_smul hd.1 c
  rw [hd.2, ofReal_inv, inv_cpow_ofReal_nonneg ha.le, cpow_neg, inv_inv, ← mul_smul] at hc
  simpa only [div_eq_mul_inv] using hc

end HasMellin
