/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.Topology.Algebra.ConstMulAction. -/
module

public import Mathlib

public section

namespace TauCeti

open Topology

open scoped Pointwise

/-- Scaling by a nonzero element of a group with zero commutes with taking the frontier, as
Mathlib's `interior_smul₀` and `closure_smul₀'` do for interior and closure. -/
theorem frontier_smul₀ {G₀ X : Type*} [GroupWithZero G₀] [MulAction G₀ X] [TopologicalSpace X]
    [ContinuousConstSMul G₀ X] {c : G₀} (hc : c ≠ 0) (s : Set X) :
    frontier (c • s) = c • frontier s :=
  ((Homeomorph.smulOfNeZero c hc).image_frontier s).symm

end TauCeti
