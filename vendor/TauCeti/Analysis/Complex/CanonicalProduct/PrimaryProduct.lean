/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.Analysis.Complex.CanonicalProduct.PrimaryProduct. -/
module

public import Mathlib
public import TauCeti.Analysis.Analytic.IsolatedZeros
public import TauCeti.Analysis.Complex.CanonicalProduct.ElementaryFactor
public import TauCeti.Analysis.Complex.DivisorFactorization
public import TauCeti.Analysis.Complex.InfiniteProd
public import TauCeti.Topology.Algebra.InfiniteSum.Real

public section

open Complex Filter Function Metric Set Topology

open scoped BigOperators

namespace Complex

section Unweighted

variable {ι : Type*} {a : ι → ℂ} {p : ι → ℕ}

private theorem eventually_div_norm_lt_one_of_summable {R : ℝ} (hR : 0 ≤ R)
    (hsum : Summable fun i ↦ (R / ‖a i‖) ^ (p i + 1)) :
    ∀ᶠ i in cofinite, R / ‖a i‖ < 1 := by
  filter_upwards [hsum.tendsto_cofinite_zero.eventually (gt_mem_nhds zero_lt_one)] with i hi
  exact (pow_lt_one_iff_of_nonneg (by positivity) (Nat.succ_ne_zero _)).mp hi

private theorem summableUniformlyOn_norm_weierstrassFactor_div_sub_one
    (hsum : ∀ R : ℝ, 0 < R → Summable fun i ↦ (R / ‖a i‖) ^ (p i + 1))
    {K : Set ℂ} (hK : IsCompact K) :
    SummableUniformlyOn (fun i z ↦ ‖weierstrassFactor (p i) (z / a i) - 1‖) K := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn continuous_id.continuousOn
  let R : ℝ := max M 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  refine (HasSumUniformlyOn.of_norm_le_summable_eventually (hsum R hR) ?_).summableUniformlyOn
  filter_upwards [eventually_div_norm_lt_one_of_summable hR.le (hsum R hR)] with i hi z hz
  rw [norm_norm]
  by_cases hai : a i = 0
  · simp [hai]
  · have hzR : ‖z‖ ≤ R := (hM z hz).trans (le_max_left M 1)
    have hquot_le : ‖z / a i‖ ≤ R / ‖a i‖ := by
      rw [norm_div]
      exact div_le_div_of_nonneg_right hzR (norm_nonneg _)
    exact (norm_weierstrassFactor_sub_one_le (p i) (hquot_le.trans hi.le)).trans
      (pow_le_pow_left₀ (norm_nonneg _) hquot_le _)

/-- On every compact set `K ⊆ ℂ`, the variable-genus primary product
`∏' i, weierstrassFactor (p i) (z / a i)` converges uniformly. -/
theorem hasProdUniformlyOn_weierstrassFactor_div
    (hsum : ∀ R : ℝ, 0 < R → Summable fun i ↦ (R / ‖a i‖) ^ (p i + 1))
    {K : Set ℂ} (hK : IsCompact K) :
    HasProdUniformlyOn (fun i z ↦ weierstrassFactor (p i) (z / a i))
      (fun z ↦ ∏' i, weierstrassFactor (p i) (z / a i)) K := by
  have htail := summableUniformlyOn_norm_weierstrassFactor_div_sub_one hsum hK
  have hcts : ∀ i, ContinuousOn (fun z ↦ weierstrassFactor (p i) (z / a i) - 1) K := fun i ↦
    (by fun_prop :
      Differentiable ℂ fun z ↦ weierstrassFactor (p i) (z / a i) - 1).continuous.continuousOn
  simpa only [add_sub_cancel] using htail.hasProdUniformlyOn_one_add_of_isCompact hK hcts

/-- A variable-genus Weierstrass primary product is entire. -/
@[fun_prop]
theorem differentiable_tprod_weierstrassFactor_div
    (hsum : ∀ R : ℝ, 0 < R → Summable fun i ↦ (R / ‖a i‖) ^ (p i + 1)) :
    Differentiable ℂ (fun z ↦ ∏' i, weierstrassFactor (p i) (z / a i)) := by
  rw [← differentiableOn_univ]
  have h := TauCeti.differentiableOn_tprod_one_add isOpen_univ
    (u := fun i z ↦ weierstrassFactor (p i) (z / a i) - 1) (fun i ↦ by fun_prop)
    (fun _ _ hK ↦ summableUniformlyOn_norm_weierstrassFactor_div_sub_one hsum hK)
  simpa only [add_sub_cancel] using h

/-- The primary product vanishes at `z` if and only if `z` occurs as a nonzero value in the root
family `a`. -/
theorem tprod_weierstrassFactor_div_eq_zero_iff
    (hsum : ∀ R : ℝ, 0 < R → Summable fun i ↦ (R / ‖a i‖) ^ (p i + 1)) (z : ℂ) :
    (∏' i, weierstrassFactor (p i) (z / a i)) = 0 ↔ ∃ i, a i ≠ 0 ∧ a i = z := by
  have h := (summableUniformlyOn_norm_weierstrassFactor_div_sub_one hsum
    (isCompact_singleton (x := z))).tprod_one_add_eq_zero_iff (mem_singleton z)
  simp only [add_sub_cancel, weierstrassFactor_div_eq_zero_iff] at h
  exact h

/-- Each point `z : ℂ` occurs at most finitely many times as a nonzero value in the root family
`a`. -/
theorem finite_setOf_ne_zero_and_eq_of_summable_div_pow
    (hsum : ∀ R : ℝ, 0 < R → Summable fun i ↦ (R / ‖a i‖) ^ (p i + 1)) (z : ℂ) :
    {i | a i ≠ 0 ∧ a i = z}.Finite := by
  have hf := (summableUniformlyOn_norm_weierstrassFactor_div_sub_one hsum
    (isCompact_singleton (x := z))).finite_setOf_exists_mem_one_add_eq_zero
  refine hf.subset fun i hi ↦ ⟨z, mem_singleton z, ?_⟩
  simp only [add_sub_cancel, weierstrassFactor_div_eq_zero_iff]
  exact hi

/-- **Exact zero multiplicities of variable-genus primary products.** At every `z : ℂ`, the
analytic order of `∏' i, weierstrassFactor (p i) (w / a i)` equals
`{i | a i ≠ 0 ∧ a i = z}.ncard`. -/
theorem analyticOrderAt_tprod_weierstrassFactor_div
    (hsum : ∀ R : ℝ, 0 < R → Summable fun i ↦ (R / ‖a i‖) ^ (p i + 1)) (z : ℂ) :
    analyticOrderAt (fun w ↦ ∏' i, weierstrassFactor (p i) (w / a i)) z =
      ({i | a i ≠ 0 ∧ a i = z}.ncard : ℕ∞) := by
  have hord := TauCeti.analyticOrderAt_tprod_one_add isOpen_univ
    (u := fun i w ↦ weierstrassFactor (p i) (w / a i) - 1) (fun i ↦ by fun_prop)
    (fun _ _ hK ↦ summableUniformlyOn_norm_weierstrassFactor_div_sub_one hsum hK) (mem_univ z)
  simp only [add_sub_cancel] at hord
  rw [hord]
  let s : Set ι := {i | a i ≠ 0 ∧ a i = z}
  have hf : s.Finite := finite_setOf_ne_zero_and_eq_of_summable_div_pow hsum z
  have hcongr : (∑' i, analyticOrderAt (fun w ↦ weierstrassFactor (p i) (w / a i)) z) =
      ∑' i, s.indicator (fun _ ↦ (1 : ℕ∞)) i := by
    refine tsum_congr fun i ↦ ?_
    by_cases hai : a i = 0
    · simp [s, hai, analyticOrderAt_eq_zero]
    · rw [analyticOrderAt_weierstrassFactor_div (p i) hai z]
      simp [s, hai, Set.indicator_apply, eq_comm]
  have : Fintype s := hf.fintype
  rw [hcongr, ← tsum_subtype, tsum_fintype]
  simp [s, Set.fintypeCard_eq_ncard]

end Unweighted

section Weighted

variable {ι : Type*} {a : ι → ℂ} {p m : ι → ℕ}

private theorem summable_sigma_div_pow (m : ι → ℕ)
    (hm : ∀ R : ℝ, 0 < R → Summable fun i ↦ (m i : ℝ) * (R / ‖a i‖) ^ (p i + 1)) :
    ∀ R : ℝ, 0 < R → Summable fun q : Σ i, Fin (m i) ↦ (R / ‖a q.1‖) ^ (p q.1 + 1) :=
  fun R hR ↦ (TauCeti.summable_sigma_fin_iff
    (a := fun i ↦ (R / ‖a i‖) ^ (p i + 1))
    (fun i ↦ pow_nonneg (div_nonneg hR.le (norm_nonneg (a i))) _) m).mpr (hm R hR)

private theorem hasProdUniformlyOn_weierstrassFactor_div_pow_sigma
    (hm : ∀ R : ℝ, 0 < R → Summable fun i ↦ (m i : ℝ) * (R / ‖a i‖) ^ (p i + 1))
    {K : Set ℂ} (hK : IsCompact K) :
    HasProdUniformlyOn (fun i z ↦ weierstrassFactor (p i) (z / a i) ^ m i)
      (fun z ↦ ∏' q : Σ i, Fin (m i), weierstrassFactor (p q.1) (z / a q.1)) K := by
  have h := (hasProdUniformlyOn_weierstrassFactor_div
    (a := fun q : Σ i, Fin (m i) ↦ a q.1) (p := fun q : Σ i, Fin (m i) ↦ p q.1)
    (summable_sigma_div_pow m hm) hK).sigma_of_finite
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h

/-- Grouping finite multiplicity fibers `Fin (m i)` over `Σ i, Fin (m i)` preserves the value of
the primary product. -/
theorem tprod_weierstrassFactor_div_pow_eq_sigma
    (hm : ∀ R : ℝ, 0 < R → Summable fun i ↦ (m i : ℝ) * (R / ‖a i‖) ^ (p i + 1)) (z : ℂ) :
    (∏' i, weierstrassFactor (p i) (z / a i) ^ m i) =
      ∏' q : Σ i, Fin (m i), weierstrassFactor (p q.1) (z / a q.1) :=
  ((hasProdUniformlyOn_weierstrassFactor_div_pow_sigma hm
    (isCompact_singleton (x := z))).hasProd (mem_singleton z)).tprod_eq

/-- Weighted primary products with natural multiplicities converge uniformly on compact sets. -/
theorem hasProdUniformlyOn_weierstrassFactor_div_pow
    (hm : ∀ R : ℝ, 0 < R → Summable fun i ↦ (m i : ℝ) * (R / ‖a i‖) ^ (p i + 1))
    {K : Set ℂ} (hK : IsCompact K) :
    HasProdUniformlyOn (fun i z ↦ weierstrassFactor (p i) (z / a i) ^ m i)
      (fun z ↦ ∏' i, weierstrassFactor (p i) (z / a i) ^ m i) K :=
  (hasProdUniformlyOn_weierstrassFactor_div_pow_sigma hm
    hK).multipliableUniformlyOn.hasProdUniformlyOn

/-- Weighted primary products with natural multiplicities converge locally uniformly on `ℂ`. -/
theorem hasProdLocallyUniformlyOn_weierstrassFactor_div_pow
    (hm : ∀ R : ℝ, 0 < R → Summable fun i ↦ (m i : ℝ) * (R / ‖a i‖) ^ (p i + 1)) :
    HasProdLocallyUniformlyOn (fun i z ↦ weierstrassFactor (p i) (z / a i) ^ m i)
      (fun z ↦ ∏' i, weierstrassFactor (p i) (z / a i) ^ m i) Set.univ :=
  hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ fun _ _ hK ↦
    hasProdUniformlyOn_weierstrassFactor_div_pow hm hK

/-- A weighted variable-genus primary product is entire. -/
@[fun_prop]
theorem differentiable_tprod_weierstrassFactor_div_pow
    (hm : ∀ R : ℝ, 0 < R → Summable fun i ↦ (m i : ℝ) * (R / ‖a i‖) ^ (p i + 1)) :
    Differentiable ℂ (fun z ↦ ∏' i, weierstrassFactor (p i) (z / a i) ^ m i) := by
  have heq : (fun z ↦ ∏' i, weierstrassFactor (p i) (z / a i) ^ m i) =
      fun z ↦ ∏' q : Σ i, Fin (m i), weierstrassFactor (p q.1) (z / a q.1) :=
    funext (tprod_weierstrassFactor_div_pow_eq_sigma hm)
  rw [heq]
  exact differentiable_tprod_weierstrassFactor_div
    (a := fun q : Σ i, Fin (m i) ↦ a q.1) (p := fun q : Σ i, Fin (m i) ↦ p q.1)
    (summable_sigma_div_pow m hm)

/-- A weighted primary product vanishes at `z` if and only if some nonzero root `a i = z` has
nonzero multiplicity `m i`. -/
theorem tprod_weierstrassFactor_div_pow_eq_zero_iff
    (hm : ∀ R : ℝ, 0 < R → Summable fun i ↦ (m i : ℝ) * (R / ‖a i‖) ^ (p i + 1)) (z : ℂ) :
    (∏' i, weierstrassFactor (p i) (z / a i) ^ m i) = 0 ↔
      ∃ i, m i ≠ 0 ∧ a i ≠ 0 ∧ a i = z := by
  rw [tprod_weierstrassFactor_div_pow_eq_sigma hm,
    tprod_weierstrassFactor_div_eq_zero_iff (summable_sigma_div_pow m hm)]
  constructor
  · rintro ⟨⟨i, k⟩, hai, hi⟩
    exact ⟨i, Nat.ne_zero_of_lt k.isLt, hai, hi⟩
  · rintro ⟨i, hmi, hai, hi⟩
    exact ⟨⟨i, ⟨0, Nat.pos_of_ne_zero hmi⟩⟩, hai, hi⟩

/-- Analytic order of a weighted primary product in terms of its sigma multiplicity fiber. -/
theorem analyticOrderAt_tprod_weierstrassFactor_div_pow
    (hm : ∀ R : ℝ, 0 < R → Summable fun i ↦ (m i : ℝ) * (R / ‖a i‖) ^ (p i + 1)) (z : ℂ) :
    analyticOrderAt (fun w ↦ ∏' j, weierstrassFactor (p j) (w / a j) ^ m j) z =
      ({q : Σ j, Fin (m j) | a q.1 ≠ 0 ∧ a q.1 = z}.ncard : ℕ∞) := by
  have heq : (fun w ↦ ∏' j, weierstrassFactor (p j) (w / a j) ^ m j) =
      fun w ↦ ∏' q : Σ j, Fin (m j), weierstrassFactor (p q.1) (w / a q.1) :=
    funext (tprod_weierstrassFactor_div_pow_eq_sigma hm)
  rw [heq]
  exact analyticOrderAt_tprod_weierstrassFactor_div (summable_sigma_div_pow m hm) z

/-- When `a` is injective and `a i ≠ 0` whenever `m i ≠ 0`, the analytic order of the weighted
primary product at `a i` is the prescribed multiplicity `m i`. -/
theorem analyticOrderAt_tprod_weierstrassFactor_div_pow_of_injective (i : ι)
    (ha : m i ≠ 0 → a i ≠ 0)
    (hm : ∀ R : ℝ, 0 < R → Summable fun j ↦ (m j : ℝ) * (R / ‖a j‖) ^ (p j + 1))
    (hinj : Function.Injective a) :
    analyticOrderAt (fun w ↦ ∏' j, weierstrassFactor (p j) (w / a j) ^ m j) (a i) = m i := by
  have hset : {q : Σ j, Fin (m j) | a q.1 ≠ 0 ∧ a q.1 = a i} = Set.range (Sigma.mk i) := by
    rw [Set.range_sigmaMk]
    ext ⟨j, k⟩
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
    refine ⟨fun ⟨_, hq⟩ ↦ hinj hq, fun hq ↦ ?_⟩
    subst hq
    exact ⟨ha (Nat.ne_zero_of_lt k.isLt), rfl⟩
  rw [analyticOrderAt_tprod_weierstrassFactor_div_pow hm (a i), hset,
    Set.ncard_range_of_injective sigma_mk_injective, Nat.card_fin]

end Weighted

end Complex
