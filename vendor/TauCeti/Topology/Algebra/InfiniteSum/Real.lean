/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.Topology.Algebra.InfiniteSum.Real. -/
module

public import Mathlib

public section

open Filter Finset

open scoped Topology NNReal

namespace TauCeti

/-- Repeating each nonnegative real term a finite natural number of times preserves
summability exactly when the multiplicity-weighted family is summable. -/
theorem summable_sigma_fin_iff {ι : Type*} {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (m : ι → ℕ) :
    Summable (fun p : Σ i, Fin (m i) ↦ a p.1) ↔
      Summable (fun i ↦ (m i : ℝ) * a i) := by
  rw [summable_sigma_of_nonneg (fun p ↦ ha p.1)]
  constructor
  · rintro ⟨_, h⟩
    simpa using h
  · intro h
    refine ⟨fun _ ↦ Summable.of_finite, ?_⟩
    simpa using h

/-- A family with summable squares eventually satisfies `b i * C ≤ 1`, for any real `C`. -/
theorem eventually_mul_le_one_of_summable_sq {ι : Type*} {b : ι → ℝ}
    (hb : Summable (fun i ↦ b i ^ 2)) (C : ℝ) : ∀ᶠ i in cofinite, b i * C ≤ 1 := by
  filter_upwards [hb.tendsto_cofinite_zero.eventually
    (ge_mem_nhds (show (0 : ℝ) < (C ^ 2 + 1)⁻¹ by positivity))] with i hi
  have hsq : (b i * C) ^ 2 ≤ 1 :=
    calc
      _ = b i ^ 2 * C ^ 2 := by ring
      _ ≤ (C ^ 2 + 1)⁻¹ * C ^ 2 := by gcongr
      _ ≤ 1 := by
        rw [inv_mul_le_iff₀ (by positivity)]
        linarith
  nlinarith

end TauCeti
