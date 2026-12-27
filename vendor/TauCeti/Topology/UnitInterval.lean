/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.Topology.UnitInterval. -/
module

public import Mathlib

public section

open Filter Set Topology

namespace unitInterval

/-- The index of the arc containing a point `s` of the unit interval, `⌊r s⌋`, except that the
end point `1` belongs to the last arc. -/
noncomputable def arcIndex (r : ℕ) (s : I) : ℕ :=
  min ⌊(r : ℝ) * s⌋₊ (r - 1)

theorem arcIndex_lt {r : ℕ} (hr : 0 < r) (s : I) : arcIndex r s < r :=
  (min_le_right _ _).trans_lt (Nat.sub_lt hr one_pos)

theorem arcIndex_le_mul (r : ℕ) (s : I) : (arcIndex r s : ℝ) ≤ r * s :=
  (Nat.cast_le.2 (min_le_left _ _)).trans (Nat.floor_le (by have := s.property.1; positivity))

theorem mul_le_arcIndex_add_one {r : ℕ} (hr : 0 < r) (s : I) :
    (r : ℝ) * s ≤ arcIndex r s + 1 := by
  rcases le_total ⌊(r : ℝ) * s⌋₊ (r - 1) with h | h
  · rw [arcIndex, min_eq_left h]
    exact (Nat.lt_floor_add_one _).le
  · rw [arcIndex, min_eq_right h]
    push_cast [Nat.cast_sub hr]
    simpa using mul_le_of_le_one_right (Nat.cast_nonneg r) s.property.2

end unitInterval
