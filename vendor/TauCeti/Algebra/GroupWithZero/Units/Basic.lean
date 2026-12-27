/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.Algebra.GroupWithZero.Units.Basic. -/
module

public import Mathlib

public section

namespace TauCeti

/-- In a group with zero, `a⁻¹` is a nonzero element `b` exactly when `a * b = 1`; with the
convention `0⁻¹ = 0`, the condition `a⁻¹ ≠ 0` rules out `a = 0`. -/
theorem inv_ne_zero_and_inv_eq_iff_mul_eq_one {G₀ : Type*} [GroupWithZero G₀] {a b : G₀} :
    a⁻¹ ≠ 0 ∧ a⁻¹ = b ↔ a * b = 1 :=
  ⟨fun ⟨ha, hb⟩ ↦ hb ▸ mul_inv_cancel₀ (inv_eq_zero.not.1 ha), fun h ↦
    ⟨inv_ne_zero (left_ne_zero_of_mul_eq_one h), inv_eq_of_mul_eq_one_right h⟩⟩

end TauCeti
