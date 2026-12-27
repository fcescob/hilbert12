/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.Analysis.Analytic.IsolatedZeros. -/
module

public import Mathlib

public section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

open scoped Topology in

/-- **An analytic function somewhere nonzero has isolated zeros.** If `g` is analytic on a
neighbourhood of a preconnected set `U` and nonzero at some point of `U`, then near every point `z`
of `U`, `g` vanishes nowhere except possibly at `z` itself. -/
theorem AnalyticOnNhd.eventually_ne_zero_nhdsNE_of_preconnected {E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {g : 𝕜 → E} {U : Set 𝕜} {x z : 𝕜}
    (hg : AnalyticOnNhd 𝕜 g U) (hU : IsPreconnected U) (hx : x ∈ U) (hgx : g x ≠ 0)
    (hz : z ∈ U) : ∀ᶠ u in 𝓝[≠] z, g u ≠ 0 :=
  (hg z hz).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun h =>
    hgx (hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU hz h hx)

end
