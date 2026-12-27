/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.Order.Northcott.Basic. -/
module

public import Mathlib

public section

namespace TauCeti

open Filter

open scoped Topology

variable {ι : Type*} (N : ι → ℕ) [Northcott N]

/-- Only finitely many indices have `N`-value at most a fixed real number, because the `N`-value
is a natural number and `N` is Northcott. -/
theorem finite_setOf_natCast_le (x : ℝ) : {i : ι | (N i : ℝ) ≤ x}.Finite :=
  (Northcott.finite_le (h := N) ⌊x⌋₊).subset fun _ hi ↦ Nat.le_floor hi

/-- The finite set of indices whose `N`-value is at most the real cutoff `x`. The cutoff is
inclusive: an index with `N i = x` belongs to `normLE N x`. -/
public noncomputable def normLE (x : ℝ) : Finset ι :=
  (finite_setOf_natCast_le N x).toFinset

/-- An index belongs to `normLE N x` exactly when its `N`-value is at most the inclusive
real cutoff `x`. -/
@[simp, grind =]
theorem mem_normLE {i : ι} {x : ℝ} : i ∈ normLE N x ↔ (N i : ℝ) ≤ x := by
  simp [normLE]

/-- Below a uniform lower bound for the `N`-values the carrier is empty. -/
theorem normLE_eq_empty_of_lt {b x : ℝ} (hb : ∀ i, b ≤ (N i : ℝ)) (hx : x < b) :
    normLE N x = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun i hi ↦ ?_
  exact absurd ((hb i).trans (mem_normLE N |>.mp hi)) (not_le.mpr hx)

/-- The inclusive summatory function of a weight `w`: the sum of `w` over all indices of
`N`-value at most `x`. -/
public noncomputable def summatory {M : Type*} [AddCommMonoid M]
    (w : ι → M) (x : ℝ) : M :=
  ∑ i ∈ normLE N x, w i

/-- Evaluating `summatory N w` at `x` gives the finite sum of `w` over `normLE N x`. -/
theorem summatory_apply {M : Type*} [AddCommMonoid M] (w : ι → M) (x : ℝ) :
    summatory N w x = ∑ i ∈ normLE N x, w i := by
  rw [summatory]

/-- Below a uniform lower bound for the `N`-values every summatory function vanishes. -/
theorem summatory_eq_zero_of_lt {M : Type*} [AddCommMonoid M] {b x : ℝ}
    (hb : ∀ i, b ≤ (N i : ℝ)) (hx : x < b) (w : ι → M) : summatory N w x = 0 := by
  simp [summatory, normLE_eq_empty_of_lt N hb hx]

end TauCeti
