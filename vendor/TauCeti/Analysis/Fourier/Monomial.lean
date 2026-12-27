/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.Analysis.Fourier.Monomial. -/
module

public import Mathlib
public import TauCeti.Analysis.SpecialFunctions.Exp.Deriv
public import TauCeti.LinearAlgebra.Pi
public import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

public section

open Complex Real

open scoped ContDiff

namespace TauCeti.UnitAddTorus

open _root_.UnitAddTorus

variable {d : Type*} [Fintype d]

/-- The value of the multivariate Fourier monomial `mFourier n` at the image of `x : d → ℝ` is
`exp (2πi ∑ i, n i * x i)`. -/
theorem mFourier_coe_apply (n : d → ℤ) (x : d → ℝ) :
    mFourier n (fun i ↦ (x i : UnitAddCircle)) = cexp (2 * π * I * ∑ i, (n i : ℂ) * x i) := by
  simp only [mFourier, ContinuousMap.coe_mk, fourier_coe_apply, ← Complex.exp_sum]
  rw [Finset.mul_sum]
  refine congrArg cexp (Finset.sum_congr rfl fun i _ ↦ ?_)
  push_cast
  ring

end TauCeti.UnitAddTorus
