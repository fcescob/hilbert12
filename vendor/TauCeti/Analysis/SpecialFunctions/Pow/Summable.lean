/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.Analysis.SpecialFunctions.Pow.Summable. -/
module

public import Mathlib

public section

namespace TauCeti

/-- **Shifted bases keep nonpositive powers summable.** If `a i ^ r` is summable for some `r ≤ 0`
and `a` is positive outside a finite set (eventually positive along the cofinite filter), then
`(c + a i) ^ r` is summable for every real `c`.

Mathlib's `Real.summable_one_div_nat_add_rpow` is the analogous shift for `|n + a| ^ (-s)` over
`n : ℕ`, where the base `n` visibly tends to infinity. Here the index type is arbitrary, and the
growth `a i → ∞` that makes `c + a i ~ a i` is derived from the summability of `a i ^ r`. -/
theorem _root_.Summable.const_add_rpow {ι : Type*} {a : ι → ℝ} {r : ℝ}
    (h : Summable fun i ↦ a i ^ r) (hr : r ≤ 0) (ha : ∀ᶠ i in Filter.cofinite, 0 < a i)
    (c : ℝ) : Summable fun i ↦ (c + a i) ^ r := by
  rcases hr.eq_or_lt with rfl | hr
  · simpa only [Real.rpow_zero] using h
  -- Summability forces `a i ^ r → 0⁺`, so `a i = (a i ^ r) ^ r⁻¹ → ∞` as `r⁻¹ < 0`.
  have htop : Filter.Tendsto a Filter.cofinite Filter.atTop := by
    have h0 : Filter.Tendsto (fun i ↦ a i ^ r) Filter.cofinite (nhdsWithin 0 (Set.Ioi 0)) :=
      tendsto_nhdsWithin_iff.2 ⟨h.tendsto_cofinite_zero,
        ha.mono fun i hi ↦ Real.rpow_pos_of_pos hi r⟩
    refine ((tendsto_rpow_neg_nhdsGT_zero (inv_lt_zero.2 hr)).comp h0).congr' ?_
    filter_upwards [ha] with i hi
    exact Real.rpow_rpow_inv hi.le hr.ne
  -- So `c + a i ~ a i`, hence `(c + a i) ^ r =Θ a i ^ r`.
  have hequiv : Asymptotics.IsEquivalent Filter.cofinite (fun i ↦ c + a i) a :=
    Asymptotics.IsEquivalent.refl.const_add_of_norm_tendsto_atTop
      (tendsto_norm_atTop_atTop.comp htop)
  refine summable_of_isBigO h (hequiv.isTheta.rpow ?_ (ha.mono fun i hi ↦ hi.le)).1
  filter_upwards [htop.eventually_ge_atTop (-c)] with i hi
  exact neg_le_iff_add_nonneg'.1 hi

end TauCeti
