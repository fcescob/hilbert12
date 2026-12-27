/-
Copyright (c) 2026 Matteo Cipollina and The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina, OpenAI Codex
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.Analysis.Complex.CanonicalProduct.ElementaryFactor. -/
module

public import Mathlib
public import TauCeti.Analysis.SpecialFunctions.Complex.Log.Taylor

public section

open scoped BigOperators

namespace Complex

/-- The Weierstrass elementary factor of genus `p`. -/
noncomputable def weierstrassFactor (p : ℕ) (z : ℂ) : ℂ :=
  (1 - z) * exp (-logTaylor (p + 1) (-z))

/-- The primary factor in terms of Mathlib's logarithmic Taylor polynomial. -/
theorem weierstrassFactor_def (p : ℕ) (z : ℂ) :
    weierstrassFactor p z = (1 - z) * exp (-logTaylor (p + 1) (-z)) := by
  rfl

/-- Every elementary factor is normalized to one at the origin. -/
@[simp]
theorem weierstrassFactor_zero (p : ℕ) : weierstrassFactor p 0 = 1 := by
  simp [weierstrassFactor_def, logTaylor_at_zero]

/-- Every elementary factor vanishes at one. -/
@[simp]
theorem weierstrassFactor_one (p : ℕ) : weierstrassFactor p 1 = 0 := by
  simp [weierstrassFactor_def]

/-- The only zero of any elementary factor is one. -/
@[simp]
theorem weierstrassFactor_eq_zero_iff (p : ℕ) {z : ℂ} :
    weierstrassFactor p z = 0 ↔ z = 1 := by
  rw [weierstrassFactor_def, mul_eq_zero, or_iff_left (exp_ne_zero _), sub_eq_zero]
  exact eq_comm

/-- With total division `z / 0 = 0`, `weierstrassFactor p (z / a)` vanishes if and only if `a ≠ 0`
and `a = z`. -/
theorem weierstrassFactor_div_eq_zero_iff (p : ℕ) (a z : ℂ) :
    weierstrassFactor p (z / a) = 0 ↔ a ≠ 0 ∧ a = z := by
  rw [weierstrassFactor_eq_zero_iff]
  by_cases ha : a = 0
  · simp [ha]
  · simp [ha, div_eq_one_iff_eq ha, eq_comm]

/-- The derivative of `E_p` is `-z ^ p * exp (-logTaylor (p + 1) (-z))`. -/
theorem hasDerivAt_weierstrassFactor (p : ℕ) (z : ℂ) :
    HasDerivAt (weierstrassFactor p)
      (-z ^ p * exp (-logTaylor (p + 1) (-z))) z := by
  have h := ((hasDerivAt_const z (1 : ℂ)).sub (hasDerivAt_id z)).mul
    ((hasDerivAt_neg_logTaylor_neg p z).cexp)
  convert h using 1
  · exact funext (weierstrassFactor_def p)
  · dsimp only [Pi.sub_apply, id_eq]
    have hg := mul_neg_geom_sum z p
    linear_combination -exp (-logTaylor (p + 1) (-z)) * hg

/-- Every primary factor is complex differentiable everywhere. -/
@[fun_prop]
theorem differentiable_weierstrassFactor (p : ℕ) :
    Differentiable ℂ (weierstrassFactor p) :=
  fun z ↦ (hasDerivAt_weierstrassFactor p z).differentiableAt

/-- Every primary factor is analytic at every complex point. -/
@[fun_prop]
theorem analyticAt_weierstrassFactor (p : ℕ) (z : ℂ) :
    AnalyticAt ℂ (weierstrassFactor p) z := by
  exact (differentiable_weierstrassFactor p).analyticAt z

/-- The derivative of a primary factor. -/
@[simp]
theorem deriv_weierstrassFactor (p : ℕ) (z : ℂ) :
    deriv (weierstrassFactor p) z = -z ^ p * exp (-logTaylor (p + 1) (-z)) :=
  (hasDerivAt_weierstrassFactor p z).deriv

/-- The unique zero of every elementary factor is simple. -/
theorem analyticOrderAt_weierstrassFactor_one (p : ℕ) :
    analyticOrderAt (weierstrassFactor p) 1 = 1 := by
  apply (analyticAt_weierstrassFactor p 1).analyticOrderAt_eq_one_of_zero_deriv_ne_zero
    (weierstrassFactor_one p)
  simp [deriv_weierstrassFactor]

/-- The rational logarithmic derivative, using total division at the unique zero. -/
theorem logDeriv_weierstrassFactor (p : ℕ) (z : ℂ) :
    logDeriv (weierstrassFactor p) z = -z ^ p / (1 - z) := by
  rw [logDeriv_apply, deriv_weierstrassFactor, weierstrassFactor_def]
  exact mul_div_mul_right _ _ (exp_ne_zero _)

/-- The radial derivative profile has total mass one on the unit interval. -/
private noncomputable abbrev primaryFactorProfile (p : ℕ) (t : ℝ) : ℝ :=
  t ^ p * Real.exp (∑ k ∈ Finset.range p, t ^ (k + 1) / (k + 1))

private theorem norm_primaryFactor_derivative_smul_le (p : ℕ) {t : ℝ} (ht : 0 ≤ t)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖-(t • z) ^ p * exp (-logTaylor (p + 1) (-(t • z)))‖ ≤
      ‖z‖ ^ p * primaryFactorProfile p t := by
  have hs : (-logTaylor (p + 1) (-(t • z))).re ≤
      ∑ k ∈ Finset.range p, t ^ (k + 1) / (k + 1) := by
    rw [neg_logTaylor_succ_neg_eq_sum, Complex.re_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    calc
      _ ≤ ‖(t • z) ^ (k + 1) / (k + 1 : ℂ)‖ := re_le_norm _
      _ = (t * ‖z‖) ^ (k + 1) / (k + 1 : ℝ) := by
        rw [norm_div, norm_pow, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht,
          ← Nat.cast_add_one, norm_natCast, Nat.cast_add_one]
      _ ≤ t ^ (k + 1) / (k + 1) := by
        gcongr
        exact mul_le_of_le_one_right ht hz
  calc
    _ ≤ ‖t • z‖ ^ p * Real.exp (∑ k ∈ Finset.range p, t ^ (k + 1) / (k + 1)) := by
      rw [norm_mul, norm_neg, norm_pow, norm_exp]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hs) (by positivity)
    _ = ‖z‖ ^ p * primaryFactorProfile p t := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, mul_pow]
      dsimp only [primaryFactorProfile]
      ring

private theorem mul_integral_deriv_weierstrassFactor (p : ℕ) (z : ℂ) :
    z * ∫ t : ℝ in 0..1, deriv (weierstrassFactor p) (t • z) =
      weierstrassFactor p z - 1 := by
  have hcont : ContinuousOn
      (fun t : ℝ ↦ deriv (weierstrassFactor p) (0 + t • z)) (Set.Icc 0 1) := by
    simp only [deriv_weierstrassFactor]
    unfold logTaylor
    fun_prop
  simpa only [zero_add, smul_eq_mul, weierstrassFactor_zero] using
    (intervalIntegral.integral_unitInterval_deriv_eq_sub
      (f := weierstrassFactor p) (f' := deriv (weierstrassFactor p)) (z₀ := 0) (z₁ := z)
      hcont (fun t _ ↦ (differentiable_weierstrassFactor p _).hasDerivAt))

private theorem integral_primaryFactorProfile (p : ℕ) :
    ∫ t : ℝ in 0..1, primaryFactorProfile p t = 1 := by
  have hd (t : ℝ) :
      -((t : ℂ) ^ p) * exp (-logTaylor (p + 1) (-(t : ℂ))) =
        -(primaryFactorProfile p t : ℂ) := by
    rw [neg_logTaylor_succ_neg_eq_sum]
    simp only [primaryFactorProfile, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_exp, Complex.ofReal_sum, Complex.ofReal_div ]
    push_cast
    ring
  have heq := mul_integral_deriv_weierstrassFactor p 1
  simp only [one_mul, real_smul, mul_one, weierstrassFactor_one,
    zero_sub, deriv_weierstrassFactor, hd, intervalIntegral.integral_neg,
    intervalIntegral.integral_ofReal, neg_inj] at heq
  exact_mod_cast heq

/-- Every primary factor differs from one by at most its first omitted power on the entire
closed unit disk, including zero genus and the factor's simple zero at one. -/
theorem norm_weierstrassFactor_sub_one_le (p : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖weierstrassFactor p z - 1‖ ≤ ‖z‖ ^ (p + 1) := by
  have hbound : ∀ᵐ t : ℝ, t ∈ Set.Ioc 0 1 →
      ‖deriv (weierstrassFactor p) (t • z)‖ ≤ ‖z‖ ^ p * primaryFactorProfile p t := by
    filter_upwards with t ht
    rw [deriv_weierstrassFactor]
    exact norm_primaryFactor_derivative_smul_le p ht.1.le hz
  rw [← mul_integral_deriv_weierstrassFactor p z, norm_mul]
  calc
    _ ≤ ‖z‖ * ∫ t : ℝ in 0..1, ‖z‖ ^ p * primaryFactorProfile p t := by
      gcongr
      exact intervalIntegral.norm_integral_le_of_norm_le zero_le_one hbound
        ((continuous_const.mul (by unfold primaryFactorProfile; fun_prop)).intervalIntegrable 0 1)
    _ = ‖z‖ ^ (p + 1) := by
      rw [intervalIntegral.integral_const_mul, integral_primaryFactorProfile, mul_one, pow_succ']

/-- Composing any elementary factor with a nonzero slope preserves its simple root. -/
theorem analyticOrderAt_weierstrassFactor_mul (p : ℕ) {c z : ℂ} (h : c * z = 1) :
    analyticOrderAt (fun w ↦ weierstrassFactor p (c * w)) z = 1 := by
  have hc : c ≠ 0 := by intro hc; simp [hc] at h
  have hd : HasDerivAt (fun w ↦ c * w) c z := by
    simpa using (hasDerivAt_id z).const_mul c
  have hg : AnalyticAt ℂ (fun w ↦ c * w) z := by fun_prop
  have heq : (fun w ↦ weierstrassFactor p (c * w)) =
      weierstrassFactor p ∘ (fun w ↦ c * w) := rfl
  rw [heq, analyticOrderAt_comp_of_deriv_ne_zero hg (by rwa [hd.deriv]), h]
  exact analyticOrderAt_weierstrassFactor_one p

/-- Analytic order of `w ↦ weierstrassFactor p (c * w)` at an arbitrary point `z : ℂ`. -/
theorem analyticOrderAt_weierstrassFactor_mul_eq_ite (p : ℕ) (c z : ℂ) :
    analyticOrderAt (fun w ↦ weierstrassFactor p (c * w)) z = if c * z = 1 then 1 else 0 := by
  split_ifs with h
  · exact analyticOrderAt_weierstrassFactor_mul p h
  · have hana : AnalyticAt ℂ (fun w ↦ weierstrassFactor p (c * w)) z := by fun_prop
    exact hana.analyticOrderAt_eq_zero.mpr (mt (weierstrassFactor_eq_zero_iff p).mp h)

/-- For a nonzero root location `a`, `w ↦ weierstrassFactor p (w / a)` has analytic order `1` at `a`
and `0` everywhere else. -/
theorem analyticOrderAt_weierstrassFactor_div (p : ℕ) {a : ℂ} (ha : a ≠ 0) (z : ℂ) :
    analyticOrderAt (fun w ↦ weierstrassFactor p (w / a)) z = if z = a then 1 else 0 := by
  simpa only [div_eq_inv_mul, inv_mul_eq_one₀ ha, eq_comm] using
    analyticOrderAt_weierstrassFactor_mul_eq_ite p a⁻¹ z

/-- The rational logarithmic derivative of the genus-one factor with slope `a`,
using total division at its pole. -/
noncomputable def logDerivWeierstrassFactorOneMul (a z : ℂ) : ℂ :=
  -a ^ 2 * z / (1 - a * z)

/-- The defining rational expression for the slope-dependent logarithmic derivative. -/
theorem logDerivWeierstrassFactorOneMul_def (a z : ℂ) :
    logDerivWeierstrassFactorOneMul a z = -a ^ 2 * z / (1 - a * z) := (rfl)

/-- The slope-dependent logarithmic derivative is quadratic in the slope while `‖a * z‖ ≤ 1 / 2`
keeps its denominator away from zero. -/
theorem norm_logDerivWeierstrassFactorOneMul_le {a z : ℂ} (h : ‖a * z‖ ≤ 1 / 2) :
    ‖logDerivWeierstrassFactorOneMul a z‖ ≤ (2 * ‖z‖) * ‖a‖ ^ 2 := by
  have hden : (1 / 2 : ℝ) ≤ ‖1 - a * z‖ := by
    have ht := norm_sub_norm_le (1 : ℂ) (a * z)
    rw [norm_one] at ht
    linarith
  calc
    _ = (‖a‖ ^ 2 * ‖z‖) / ‖1 - a * z‖ := by
      rw [logDerivWeierstrassFactorOneMul_def, norm_div, norm_mul, norm_neg, norm_pow]
    _ ≤ (‖a‖ ^ 2 * ‖z‖) / (1 / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
    _ = (2 * ‖z‖) * ‖a‖ ^ 2 := by ring

/-- At an inverse slope `ρ⁻¹`, the logarithmic derivative is the paired fraction
`1 / (z - ρ) + 1 / ρ` away from the zero `ρ` of the factor. -/
theorem logDerivWeierstrassFactorOneMul_inv {ρ z : ℂ} (hρ : ρ ≠ 0) (hz : z ≠ ρ) :
    logDerivWeierstrassFactorOneMul ρ⁻¹ z = 1 / (z - ρ) + 1 / ρ := by
  have hd : 1 - ρ⁻¹ * z ≠ 0 := sub_ne_zero.mpr fun h ↦
    hz ((inv_mul_eq_one₀ hρ).mp h.symm).symm
  rw [logDerivWeierstrassFactorOneMul_def]
  field_simp [hρ, hd, sub_ne_zero.mpr hz]
  ring

/-- The paired rational logarithmic derivative of an elementary factor with a complex slope. -/
@[simp]
theorem logDeriv_weierstrassFactor_one_mul (a z : ℂ) :
    logDeriv (fun w ↦ weierstrassFactor 1 (a * w)) z = logDerivWeierstrassFactorOneMul a z := by
  rw [logDerivWeierstrassFactorOneMul_def]
  have hd : HasDerivAt (fun w : ℂ ↦ a * w) a z := by
    simpa using (hasDerivAt_id z).const_mul a
  rw [logDeriv_fun_comp (differentiable_weierstrassFactor 1 _) hd.differentiableAt,
    logDeriv_weierstrassFactor 1, hd.deriv]
  ring

end Complex
