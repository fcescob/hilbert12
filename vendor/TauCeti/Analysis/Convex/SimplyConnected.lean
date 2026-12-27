/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.Analysis.Convex.SimplyConnected. -/
module

public import Mathlib

public section

variable {E : Type*} [AddCommMonoid E] [MulActionWithZero ℝ E] [TopologicalSpace E]
  [ContinuousAdd E] [ContinuousSMul ℝ E] {s : Set E}

/-- A nonempty star-convex subset of a topological additive commutative monoid with a continuous
`MulActionWithZero` of `ℝ` (in particular, a real topological vector space) is simply connected. -/
protected theorem StarConvex.isSimplyConnected {x : E} (h : StarConvex ℝ x s) (hne : s.Nonempty) :
    IsSimplyConnected s := by
  obtain ⟨y, hy⟩ := hne
  have : ContractibleSpace s := (contractible_iff_id_nullhomotopic s).2
    ⟨⟨x, h.segment_subset hy (left_mem_segment ℝ x y)⟩,
      ⟨⟨⟨fun p ↦ ⟨p.1.val • x + (1 - p.1.val) • (p.2 : E),
          h p.2.property p.1.property.1 (sub_nonneg.2 p.1.property.2) (add_sub_cancel _ _)⟩,
        by fun_prop⟩,
        fun _ ↦ by simp, fun _ ↦ by simp⟩⟩⟩
  exact SimplyConnectedSpace.ofContractible s

/-- A nonempty convex subset of a topological additive commutative monoid with a continuous
`MulActionWithZero` of `ℝ` (in particular, a real topological vector space) is simply connected. -/
protected theorem Convex.isSimplyConnected (hs : Convex ℝ s) (hne : s.Nonempty) :
    IsSimplyConnected s :=
  let ⟨_, hx⟩ := hne
  (hs.starConvex hx).isSimplyConnected hne
