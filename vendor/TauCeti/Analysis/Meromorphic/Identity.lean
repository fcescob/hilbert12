/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.Analysis.Meromorphic.Identity. -/
module

public import Mathlib

public section

open Filter Set

open scoped Topology

section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {f g : 𝕜 → E} {U : Set 𝕜} {x y : 𝕜}

/-- Equality of meromorphic punctured germs propagates over a preconnected set. -/
theorem MeromorphicOn.eventuallyEq_of_isPreconnected
    (hf : MeromorphicOn f U) (hg : MeromorphicOn g U) (hU : IsPreconnected U)
    (hx : x ∈ U) (hy : y ∈ U) (hfg : f =ᶠ[𝓝[≠] x] g) :
    f =ᶠ[𝓝[≠] y] g := by
  rw [eventuallyEq_iff_sub] at hfg ⊢
  exact meromorphicOrderAt_eq_top_iff.mp <|
    (hf.sub hg).meromorphicOrderAt_eq_top_of_isPreconnected hU hx hy
      (meromorphicOrderAt_eq_top_iff.mpr hfg)

/-- For meromorphic normal forms, one punctured germ determines all values on a
preconnected set. -/
theorem MeromorphicNFOn.eqOn_of_isPreconnected
    (hf : MeromorphicNFOn f U) (hg : MeromorphicNFOn g U) (hU : IsPreconnected U)
    (hx : x ∈ U) (hfg : f =ᶠ[𝓝[≠] x] g) : EqOn f g U := by
  intro y hy
  exact ((hf hy).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds (hg hy) |>.mp
    (hf.meromorphicOn.eventuallyEq_of_isPreconnected hg.meromorphicOn hU hx hy hfg)).eq_of_nhds

end
