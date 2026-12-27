/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.Topology.ContinuousOn.PuncturedNhds. -/
module

public import Mathlib

public section

open Filter Function Topology

variable {α β : Type*} [TopologicalSpace α] [TopologicalSpace β] {f : α → β} {x : α}

/-- An injective map continuous at `x` sends punctured neighbourhoods of `x` to punctured
neighbourhoods of `f x`. -/
theorem ContinuousAt.tendsto_nhdsNE (hf : ContinuousAt f x) (hinj : Injective f) :
    Tendsto f (𝓝[≠] x) (𝓝[≠] (f x)) :=
  hf.continuousWithinAt.tendsto_nhdsWithin fun _ hy hxy ↦ hy (hinj hxy)
