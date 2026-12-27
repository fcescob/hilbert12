/-
Copyright (c) 2018 Chris Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Hughes, Abhimanyu Pallavi Sudhir, Jean Lo, Calle Sönne, Sébastien Gouëzel,
  Rémy Degenne, David Loeffler
-/
/- Backport of `Complex.ofReal_mul_cpow` for Lean 4.35.0-rc2, adapted from
   `Complex.mul_cpow_ofReal_nonneg` in Mathlib.Analysis.SpecialFunctions.Pow.Complex. -/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

public section

namespace Complex

theorem ofReal_mul_cpow {a : ℝ} (ha : 0 ≤ a) (b r : ℂ) : (a * b) ^ r = a ^ r * b ^ r := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp [hr]
  rcases eq_or_ne b 0 with rfl | hb
  · simp [hr]
  have ha₀ : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha'.ne'
  rw [cpow_def_of_ne_zero (mul_ne_zero ha₀ hb), log_ofReal_mul ha' hb, ofReal_log ha,
    add_mul, exp_add, ← cpow_def_of_ne_zero ha₀, ← cpow_def_of_ne_zero hb]

end Complex
