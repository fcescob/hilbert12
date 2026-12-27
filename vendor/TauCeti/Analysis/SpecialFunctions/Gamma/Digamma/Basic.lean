/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.Analysis.SpecialFunctions.Gamma.Digamma.Basic. -/
module

public import Mathlib
public import TauCeti.Analysis.Calculus.LogDeriv
public import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

public section

namespace Complex

/-- The digamma function is analytic at every `s` that is not a nonpositive integer. -/
@[fun_prop]
theorem analyticAt_digamma {s : ℂ} (hs : ∀ n : ℕ, s ≠ -(n : ℂ)) : AnalyticAt ℂ digamma s := by
  simpa only [digamma_def] using (analyticAt_Gamma hs).logDeriv (Gamma_ne_zero hs)

/-- The digamma function is analytic on the right half-plane `0 < Re s`. -/
theorem analyticOnNhd_digamma_re_pos : AnalyticOnNhd ℂ digamma {s : ℂ | 0 < s.re} :=
  fun _ hs => analyticAt_digamma (ne_neg_natCast_of_re_pos hs)

end Complex
