/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.LinearAlgebra.BilinearForm.Dual.Basis. -/
module

public import Mathlib

public section

open Finset Module

namespace LinearMap

variable {K V W ι ι' : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [DecidableEq ι] [DecidableEq ι']

namespace BilinForm

variable {B : LinearMap.BilinForm K V} (hB : B.Nondegenerate)

variable [Fintype ι]

/-- **Expansion in the dual basis**, with the coefficients read off by `b`. -/
@[simp]
theorem sum_apply_smul_dualBasis (b : Basis ι K V) (v : V) :
    ∑ i, B v (b i) • B.dualBasis hB b i = v := by
  simp only [← dualBasis_repr_apply hB, Basis.sum_repr]

end BilinForm

variable (f : V →ₗ[K] V →ₗ[K] W) {B : LinearMap.BilinForm K V} (hB : B.Nondegenerate) [Fintype ι]

/-- **Expansion of the second argument of a bilinear map in the dual basis**, with the
coefficients read off by `b`. -/
@[simp]
theorem sum_apply_smul_apply_dualBasis (b : Basis ι K V) (u v : V) :
    ∑ i, B v (b i) • f u (B.dualBasis hB b i) = f u v := by
  conv_rhs => rw [← BilinForm.sum_apply_smul_dualBasis hB b v]
  simp only [map_sum, map_smul]

end LinearMap
