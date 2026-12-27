/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.Analysis.PSeries. -/
module

public import Mathlib
public import TauCeti.Analysis.SpecialFunctions.Log.Base
public import TauCeti.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.SpecialFunctions.Pow.Summable

public section

namespace TauCeti

open Filter Topology

/-- Weighted reciprocal powers are summable when the weighted sublevel counts grow at a
strictly smaller power. The radii are at least one and every sublevel set is finite. -/
theorem summable_mul_rpow_of_count_growth {ι : Type*} (r w : ι → ℝ)
    (hr : ∀ i, 1 ≤ r i) (hw : ∀ i, 0 ≤ w i)
    (hfinite : ∀ R : ℝ, {i | r i ≤ R}.Finite)
    {C B p : ℝ} (hp : 0 ≤ p) (hBp : B < p)
    (hcount : ∀ᶠ R : ℝ in atTop,
      (∑' i : {i | r i ≤ R}, w i) ≤ C * R ^ B) :
    Summable (fun i ↦ w i * (r i) ^ (-p)) := by
  classical
  -- Partition the radii into dyadic annuli, each with a finite index set.
  let bin (i : ι) : ℕ := ⌊Real.logb 2 (r i)⌋₊
  have hb (i : ι) : (2 : ℝ) ^ bin i ≤ r i ∧ r i < (2 : ℝ) ^ (bin i + 1) :=
    ⟨Real.pow_natFloor_logb_le_self (by norm_num) (hr i),
      Real.lt_pow_natFloor_logb_add_one (by norm_num) (by linarith [hr i])⟩
  have hbinfinite (n : ℕ) : {i | bin i = n}.Finite :=
    (hfinite ((2 : ℝ) ^ (n + 1))).subset (fun i hi ↦ by
      have hi' : bin i = n := hi
      rw [Set.mem_ofPred_eq]
      simpa only [hi'] using (hb i).2.le)
  let (n : ℕ) : Fintype {i | bin i = n} := (hbinfinite n).fintype
  let (R : ℝ) : Fintype {i | r i ≤ R} := (hfinite R).fintype
  rw [summable_partition (fun i ↦ mul_nonneg (hw i) (Real.rpow_nonneg (by linarith [hr i]) _))
    (s := fun n ↦ {i | bin i = n}) (fun i ↦ ⟨bin i, rfl, fun n hn ↦ hn.symm⟩)]
  refine ⟨fun n ↦ Summable.of_finite, ?_⟩
  -- The annular upper bounds form a convergent geometric series because B < p.
  let q : ℝ := 2 ^ (B - p)
  have hq0 : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hBp)
  have hgeo := (summable_geometric_of_lt_one hq0 hq1).mul_left (C * 2 ^ B)
  apply hgeo.of_norm_bounded_eventually_nat
  have ht : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (n + 1)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
      (tendsto_add_atTop_nat 1)
  filter_upwards [ht.eventually hcount] with n hn
  have hsum0 : 0 ≤ ∑' i : {i | bin i = n}, w i * (r i) ^ (-p) :=
    tsum_nonneg (fun i ↦ mul_nonneg (hw i) (Real.rpow_nonneg (by linarith [hr i]) _))
  rw [Real.norm_eq_abs, abs_of_nonneg hsum0]
  -- Compare the weight of one annulus with the enclosing sublevel count.
  have hweight : (∑' i : {i | bin i = n}, w i) ≤
      ∑' i : {i | r i ≤ (2 : ℝ) ^ (n + 1)}, w i := by
    let e : {i | bin i = n} → {i | r i ≤ (2 : ℝ) ^ (n + 1)} :=
      fun i ↦ ⟨i, by
        have hi : bin i = n := i.property
        rw [Set.mem_ofPred_eq]
        simpa only [hi] using (hb i).2.le⟩
    apply Summable.tsum_le_tsum_of_inj e
      (fun i j h ↦ Subtype.ext (congrArg
        (fun t : {i | r i ≤ (2 : ℝ) ^ (n + 1)} ↦ (t : ι)) h))
      (fun i _ ↦ hw i) (fun i ↦ le_rfl) Summable.of_finite Summable.of_finite
  have hscale : ((2 : ℝ) ^ (n + 1)) ^ B * ((2 : ℝ) ^ n) ^ (-p) =
      2 ^ B * q ^ n := by
    simpa only [q, sub_eq_add_neg] using Real.pow_succ_rpow_mul_pow_rpow two_pos B (-p) n
  calc
    _ ≤ ∑' i : {i | bin i = n}, w i * ((2 : ℝ) ^ n) ^ (-p) := by
      apply Summable.tsum_le_tsum _ Summable.of_finite Summable.of_finite
      intro i
      apply mul_le_mul_of_nonneg_left _ (hw i)
      apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (neg_nonpos.mpr hp)
      have hi : bin i = n := i.property
      simpa only [hi] using (hb i).1
    _ = (∑' i : {i | bin i = n}, w i) * ((2 : ℝ) ^ n) ^ (-p) := tsum_mul_right
    _ ≤ (C * ((2 : ℝ) ^ (n + 1)) ^ B) * ((2 : ℝ) ^ n) ^ (-p) :=
      mul_le_mul_of_nonneg_right (hweight.trans hn) (by positivity)
    _ = (C * 2 ^ B) * q ^ n := by rw [mul_assoc, hscale]; ring

end TauCeti
