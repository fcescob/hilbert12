/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.Analysis.SpecialFunctions.Gamma.LogDeriv. -/
module

public import Mathlib
public import TauCeti.Analysis.SpecialFunctions.Gamma.Archimedean
public import TauCeti.Analysis.SpecialFunctions.Gamma.GaussSeries
public import TauCeti.Analysis.SpecialFunctions.Pow.Summable

public section

namespace Complex

/-- The logarithmic derivative of the real-place gamma factor, away from its poles. -/
theorem logDeriv_Gammaℝ {s : ℂ} (hs : ∀ n : ℕ, s ≠ -(2 * n)) :
    logDeriv Gammaℝ s = digamma (s / 2) / 2 - (Real.log Real.pi : ℂ) / 2 := by
  have hh : ∀ n : ℕ, s / 2 ≠ -(n : ℂ) := by
    intro n hn
    apply hs n
    linear_combination 2 * hn
  have hp := ((hasDerivAt_id' s).neg.div_const 2).const_cpow
    (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero))
  simp only [Pi.neg_apply] at hp
  have hne : (Real.pi : ℂ) ^ (-s / 2) ≠ 0 := by simp [Real.pi_ne_zero]
  have hlog : logDeriv (fun z : ℂ ↦ (Real.pi : ℂ) ^ (-z / 2)) s =
      -(Real.log Real.pi : ℂ) / 2 := by
    have hg := (hasDerivAt_id' s).neg.div_const 2
    simp only [Pi.neg_apply] at hg
    rw [logDeriv_fun_comp (f := fun w : ℂ ↦ (Real.pi : ℂ) ^ w)
      (g := fun z : ℂ ↦ -z / 2)
      (by fun_prop (disch := exact Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero)))
      (by fun_prop), logDeriv_const_cpow (ofReal_ne_zero.mpr Real.pi_ne_zero),
      hg.deriv, ← ofReal_log Real.pi_pos.le]
    ring
  rw [show Gammaℝ = fun z : ℂ ↦ (Real.pi : ℂ) ^ (-z / 2) * Gamma (z / 2) from
    funext Gammaℝ_def]
  rw [logDeriv_fun_mul (f := fun z : ℂ ↦ (Real.pi : ℂ) ^ (-z / 2))
    (g := fun z ↦ Gamma (z / 2)) s hne (Gamma_ne_zero hh) hp.differentiableAt
    ((differentiableAt_Gamma _ hh).comp s (by fun_prop)), hlog,
    ((hasDerivAt_id' s).div_const 2).logDeriv_Gamma hh]
  ring

/-- The logarithmic derivative of the complex-place gamma factor, away from its poles. -/
theorem logDeriv_Gammaℂ {s : ℂ} (hs : ∀ n : ℕ, s ≠ -(n : ℂ)) :
    logDeriv Gammaℂ s = digamma s - (Real.log (2 * Real.pi) : ℂ) := by
  have hb : (2 : ℂ) * Real.pi ≠ 0 := by simp [Real.pi_ne_zero]
  have hp := (hasDerivAt_id' s).neg.const_cpow (Or.inl hb)
  simp only [Pi.neg_apply] at hp
  have hne : ((2 : ℂ) * Real.pi) ^ (-s) ≠ 0 := by simp [hb]
  have hlog : logDeriv (fun z : ℂ ↦ ((2 : ℂ) * Real.pi) ^ (-z)) s =
      -(Real.log (2 * Real.pi) : ℂ) := by
    rw [logDeriv_const_cpow_neg hb]
    have hreal : Complex.log ((2 : ℂ) * Real.pi) = (Real.log (2 * Real.pi) : ℂ) := by
      rw [← ofReal_ofNat, ← ofReal_mul, ← ofReal_log (by positivity)]
    exact congrArg Neg.neg hreal
  have heq : Gammaℂ = fun z : ℂ ↦ 2 * (((2 : ℂ) * Real.pi) ^ (-z) * Gamma z) := by
    ext z
    rw [Gammaℂ_def]
    ring
  rw [heq, logDeriv_const_mul s 2 (by norm_num),
    logDeriv_fun_mul (f := fun z : ℂ ↦ ((2 : ℂ) * Real.pi) ^ (-z))
      (g := Gamma) s hne (Gamma_ne_zero hs) hp.differentiableAt
      (differentiableAt_Gamma _ hs), hlog, ← digamma_def]
  ring

end Complex
