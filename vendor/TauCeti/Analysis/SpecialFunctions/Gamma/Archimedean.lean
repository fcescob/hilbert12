/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex, The Tau Ceti contributors
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.Analysis.SpecialFunctions.Gamma.Archimedean. -/
module

public import Mathlib
public import TauCeti.Analysis.SpecialFunctions.Pow.OfRealMul

public section

namespace Complex

/-- Twice the real archimedean factor at `2 * z` is `2 ^ z` times the complex archimedean factor
at `z`, including at the nonpositive integers where both sides vanish. -/
theorem two_mul_Gammaℝ_two_mul (z : ℂ) : 2 * Gammaℝ (2 * z) = 2 ^ z * Gammaℂ z := by
  have h2π : ((2 : ℂ) * Real.pi) ^ (-z) = (2 : ℂ) ^ (-z) * (Real.pi : ℂ) ^ (-z) := by
    simpa using ofReal_mul_cpow zero_le_two (Real.pi : ℂ) (-z)
  have h2 : (2 : ℂ) ^ z * (2 : ℂ) ^ (-z) = 1 := by
    rw [← cpow_add _ _ two_ne_zero, add_neg_cancel, cpow_zero]
  rw [Gammaℝ_def, Gammaℂ_def, neg_div, mul_div_cancel_left₀ _ two_ne_zero, h2π]
  linear_combination 2 * (Real.pi : ℂ) ^ (-z) * Gamma z * h2.symm

/-- Deligne's complex archimedean factor `Gammaℂ` is nonzero on the open right half-plane. -/
theorem Gammaℂ_ne_zero_of_re_pos {s : ℂ} (hs : 0 < s.re) : Gammaℂ s ≠ 0 := by
  rw [Gammaℂ_def]
  exact mul_ne_zero (mul_ne_zero two_ne_zero (by simp [Real.pi_ne_zero]))
    (Gamma_ne_zero_of_re_pos hs)

end Complex
