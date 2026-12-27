/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.Topology.UniformSpace.LocallyUniformConvergence. -/
module

public import Mathlib

public section

open Filter Function Metric Set Topology Uniformity

/-- Uniform convergence along `p` passes to any filter `q` that `g` maps into `p`; for instance,
from a sequence to a subsequence. -/
theorem TendstoUniformlyOn.comp_tendsto {ι ι' α β : Type*} [UniformSpace β] {F : ι → α → β}
    {f : α → β} {p : Filter ι} {s : Set α} {g : ι' → ι} {q : Filter ι'}
    (h : TendstoUniformlyOn F f p s) (hg : Tendsto g q p) :
    TendstoUniformlyOn (F ∘ g) f q s :=
  fun u hu ↦ hg.eventually (h u hu)
