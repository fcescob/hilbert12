/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.Analysis.Complex.GrowthOrder. -/
module

public import Mathlib
public import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics

public section

open Complex Filter Asymptotics Bornology Topology

namespace TauCeti

/-- `f` has order at most `A`: for every `A' > A`, `f s = O(exp ‖s‖ ^ A')` as `‖s‖ → ∞`.
Entirety is not part of the predicate. -/
def OrderLE (f : ℂ → ℂ) (A : ℝ) : Prop :=
  ∀ A' > A, f =O[cobounded ℂ] fun s ↦ Real.exp (‖s‖ ^ A')

variable {f g : ℂ → ℂ} {A B : ℝ}

/-- The defining property of `OrderLE`. -/
theorem orderLE_def :
    OrderLE f A ↔ ∀ A' > A, f =O[cobounded ℂ] fun s ↦ Real.exp (‖s‖ ^ A') :=
  Iff.rfl

namespace OrderLE

/-- A function of order at most `A` is `O(exp ‖s‖ ^ A')` for every `A' > A`. -/
theorem isBigO (h : OrderLE f A) {A' : ℝ} (hA' : A < A') :
    f =O[cobounded ℂ] fun s ↦ Real.exp (‖s‖ ^ A') :=
  h A' hA'

end OrderLE

namespace OrderLE

/-- **Liouville's theorem for functions of negative order.** An entire function of order at most
`A < 0` is constant. -/
theorem isConst (h : OrderLE f A) (hf : Differentiable ℂ f) (hA : A < 0) : f.IsConst := by
  apply hf.apply_eq_apply_of_bounded
  apply hf.continuous.isBounded_range_iff_isBigO.mpr
  rw [← Metric.cobounded_eq_cocompact]
  refine (h 0 hA).trans <| (isBigO_const_one ℝ (Real.exp 1) _).congr_left fun s ↦ ?_
  rw [Real.rpow_zero]

end OrderLE

end TauCeti
