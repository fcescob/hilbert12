/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.Analysis.SpecialFunctions.Complex.Exp.LogDeriv. -/
module

public import Mathlib

public section

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ] {g L : 𝕜 → ℂ} {x : 𝕜}

/-- The logarithmic derivative of `exp ∘ L` is the derivative of `L`. -/
theorem logDeriv_cexp (hL : DifferentiableAt 𝕜 L x) :
    logDeriv (fun y ↦ Complex.exp (L y)) x = deriv L x := by
  rw [logDeriv_apply, deriv_cexp hL, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]

/-- Multiplying by `exp ∘ L` adds the derivative of `L` to the logarithmic derivative. -/
theorem logDeriv_mul_cexp (hgx : g x ≠ 0) (hg : DifferentiableAt 𝕜 g x)
    (hL : DifferentiableAt 𝕜 L x) :
    logDeriv (fun y ↦ g y * Complex.exp (L y)) x = logDeriv g x + deriv L x := by
  rw [logDeriv_fun_mul x hgx (Complex.exp_ne_zero _) hg hL.cexp, logDeriv_cexp hL]

/-- Multiplying by `exp ∘ L` on the left adds the derivative of `L` to the logarithmic
derivative. -/
theorem logDeriv_cexp_mul (hgx : g x ≠ 0) (hg : DifferentiableAt 𝕜 g x)
    (hL : DifferentiableAt 𝕜 L x) :
    logDeriv (fun y ↦ Complex.exp (L y) * g y) x = deriv L x + logDeriv g x := by
  rw [logDeriv_fun_mul x (Complex.exp_ne_zero _) hgx hL.cexp hg, logDeriv_cexp hL]

end TauCeti
