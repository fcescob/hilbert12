/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.Topology.Order.OrderClosed. -/
module

public import Mathlib

public section

open Filter Topology

namespace TauCeti

/-- The frontier of a finite intersection of strict sublevel sets `{x | f j x < g j x}` of
continuous functions lies in the union of the level sets `{x | f j x = g j x}`. This is the
finite-intersection form of Mathlib's `frontier_lt_subset_eq`. -/
theorem frontier_iInter_lt_subset_iUnion_eq {X α ι : Type*} [TopologicalSpace X]
    [LinearOrder α] [TopologicalSpace α] [OrderClosedTopology α] [Finite ι] {f g : ι → X → α}
    (hf : ∀ j, Continuous (f j)) (hg : ∀ j, Continuous (g j)) :
    frontier (⋂ j, {x | f j x < g j x}) ⊆ ⋃ j, {x | f j x = g j x} := by
  intro x hx
  rw [(isOpen_iInter_of_finite fun j ↦ isOpen_lt (hf j) (hg j)).frontier_eq] at hx
  have hle (j : ι) : f j x ≤ g j x :=
    closure_lt_subset_le (hf j) (hg j) (closure_mono (Set.iInter_subset _ j) hx.1)
  have hn : ¬ ∀ j, f j x < g j x := fun h ↦ hx.2 (Set.mem_iInter.2 h)
  push Not at hn
  obtain ⟨j, hj⟩ := hn
  exact Set.mem_iUnion.2 ⟨j, (hle j).antisymm hj⟩

end TauCeti
