/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.NumberTheory.LSeries.ThreeFourOne. -/
module

public import Mathlib
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.NonnegCombination

public section

namespace TauCeti.LSeries

open Complex

noncomputable section

/-- The `3-4-1` coefficients indexed by frequency: `3`, `4`, and `1` at `0`, `1`, and `2`, and
`0` at every larger frequency. -/
def threeFourOneCoeff (k : ℕ) : ℝ := ([3, 4, 1] : List ℝ).getD k 0

/-- The `3-4-1` trigonometric expression evaluated at a complex phase. -/
def threeFourOneCombination (z : ℂ) : ℝ := 3 + 4 * z.re + (z ^ 2).re

/-- The `3-4-1` coefficient at frequency `0` is `3`. -/
@[simp] theorem threeFourOneCoeff_zero : threeFourOneCoeff 0 = 3 := (rfl)

/-- The `3-4-1` coefficient at frequency `1` is `4`. -/
@[simp] theorem threeFourOneCoeff_one : threeFourOneCoeff 1 = 4 := (rfl)

/-- The `3-4-1` coefficient at frequency `2` is `1`. -/
@[simp] theorem threeFourOneCoeff_two : threeFourOneCoeff 2 = 1 := (rfl)

/-- The defining formula for `threeFourOneCombination`. -/
theorem threeFourOneCombination_def (z : ℂ) :
    threeFourOneCombination z = 3 + 4 * z.re + (z ^ 2).re := (rfl)

/-- The abstract finite combination with the `3-4-1` coefficients is the usual concrete
expression. -/
@[simp]
theorem trigonometricCombination_threeFourOne (z : ℂ) :
    trigonometricCombination (Finset.range 3) (fun k ↦ (threeFourOneCoeff k : ℂ)) id z =
      threeFourOneCombination z := by
  simp [trigonometricCombination_def, threeFourOneCombination_def, Finset.sum_range_succ]

/-- On the unit circle the `3-4-1` expression is twice a square. -/
theorem threeFourOneCombination_eq_two_mul_sq {z : ℂ} (hz : ‖z‖ = 1) :
    threeFourOneCombination z = 2 * (z.re + 1) ^ 2 := by
  rw [threeFourOneCombination_def, pow_two, mul_re, ← sq, ← sq,
    ← Complex.sq_norm_sub_sq_re, hz]
  ring

/-- The `3-4-1` coefficients at the frequencies `0`, `1`, and `2` form a finite nonnegative
trigonometric combination. -/
theorem isNonnegativeTrigonometricCombination_threeFourOne :
    IsNonnegativeTrigonometricCombination (Finset.range 3) (fun k ↦ (threeFourOneCoeff k : ℂ))
      id := by
  intro z hz
  rw [trigonometricCombination_threeFourOne, threeFourOneCombination_eq_two_mul_sq hz]
  positivity

/-- The `3-4-1` inequality for logarithms of three Euler factors in the open unit disk. -/
theorem threeFourOne_re_neg_log_one_sub_nonneg {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    0 ≤ 3 * (-log (1 - a)).re + 4 * (-log (1 - a * z)).re +
      (-log (1 - a * z ^ 2)).re := by
  have h := sum_re_neg_log_one_sub_nonneg
    isNonnegativeTrigonometricCombination_threeFourOne ha₀ ha₁ hz
  simp [Finset.sum_range_succ] at h ⊢
  linarith

end

end TauCeti.LSeries
