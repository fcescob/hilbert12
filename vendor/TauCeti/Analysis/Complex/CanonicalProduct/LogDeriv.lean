/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.Analysis.Complex.CanonicalProduct.LogDeriv. -/
module

public import Mathlib
public import TauCeti.Analysis.Complex.CanonicalProduct.Convergence

public section

open Complex Filter Metric Topology

open scoped BigOperators

namespace Complex

variable {ι : Type*} (a : ι → ℂ) (ha : Summable (fun i ↦ ‖a i‖ ^ 2))

include ha

private theorem exists_summable_logDerivWeierstrassFactorOneMul_majorant
    {K : Set ℂ} (hK : IsCompact K) :
    ∃ u : ι → ℝ, Summable u ∧ ∀ᶠ i in cofinite, ∀ z ∈ K,
      ‖logDerivWeierstrassFactorOneMul (a i) z‖ ≤ u i := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn continuous_id.continuousOn
  let C : ℝ := max M 1
  refine ⟨fun i ↦ (2 * C) * ‖a i‖ ^ 2, ha.mul_left _, ?_⟩
  filter_upwards [TauCeti.eventually_mul_le_one_of_summable_sq ha (2 * C)] with i hsmall z hz
  have hzC : ‖z‖ ≤ C := (hM z hz).trans (le_max_left _ _)
  have hzsmall : ‖a i * z‖ ≤ 1 / 2 := by
    rw [norm_mul]
    have ht := mul_le_mul_of_nonneg_left hzC (norm_nonneg (a i))
    nlinarith
  exact (norm_logDerivWeierstrassFactorOneMul_le hzsmall).trans (by gcongr)

/-- The paired rational terms are absolutely summable at every point, using total division. -/
theorem summable_norm_logDerivWeierstrassFactorOneMul (z : ℂ) :
    Summable (fun i ↦ ‖logDerivWeierstrassFactorOneMul (a i) z‖) := by
  obtain ⟨u, hu, hb⟩ := exists_summable_logDerivWeierstrassFactorOneMul_majorant a ha
    (isCompact_singleton (x := z))
  apply hu.of_norm_bounded_eventually
  filter_upwards [hb] with i hi
  simpa only [Real.norm_eq_abs, abs_norm] using hi z (Set.mem_singleton z)

end Complex

namespace Complex

private theorem logDeriv_weierstrassFactor_one_mul_pow (a z : ℂ) (m : ℕ) :
    logDeriv (fun w ↦ weierstrassFactor 1 (a * w) ^ m) z =
      (m : ℂ) * (logDerivWeierstrassFactorOneMul a z) := by
  rw [logDeriv_fun_pow (by fun_prop), logDeriv_weierstrassFactor_one_mul]

variable {ι : Type*} (a : ι → ℂ) (m : ι → ℕ)
  (hm : Summable (fun i ↦ (m i : ℝ) * ‖a i‖ ^ 2))

include hm

/-- The paired rational terms with natural multiplicities are absolutely summable. -/
theorem summable_norm_natCast_mul_logDerivWeierstrassFactorOneMul (z : ℂ) :
    Summable (fun i ↦ ‖(m i : ℂ) * (logDerivWeierstrassFactorOneMul (a i) z)‖) := by
  have hs := (summable_norm_logDerivWeierstrassFactorOneMul (fun p : Σ i, Fin (m i) ↦ a p.1)
    ((TauCeti.summable_sigma_fin_iff (fun i ↦ sq_nonneg ‖a i‖) m).mpr hm) z).sigma
  simpa only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, norm_mul, norm_natCast] using hs

/-- Off the roots, the logarithmic derivative is the absolutely convergent weighted paired
series. -/
theorem logDeriv_tprod_weierstrassFactor_one_pow {z : ℂ}
    (hz : ∀ i, m i ≠ 0 → a i * z ≠ 1) :
    logDeriv (fun w ↦ ∏' i, weierstrassFactor 1 (a i * w) ^ m i) z =
      ∑' i, (m i : ℂ) * (logDerivWeierstrassFactorOneMul (a i) z) := by
  have hne : ∀ i, weierstrassFactor 1 (a i * z) ^ m i ≠ 0 := by
    intro i
    by_cases hmi : m i = 0
    · simp [hmi]
    · apply pow_ne_zero
      intro hzero
      exact hz i hmi ((weierstrassFactor_eq_zero_iff 1).mp hzero)
  have hp : (∏' i, weierstrassFactor 1 (a i * z) ^ m i) ≠ 0 := by
    rw [ne_eq, tprod_weierstrassFactor_one_pow_eq_zero_iff a m hm]
    rintro ⟨i, hi, hzero⟩
    exact hz i hi hzero
  have hs : Summable (fun i ↦ logDeriv (fun w ↦ weierstrassFactor 1 (a i * w) ^ m i) z) := by
    simpa only [logDeriv_weierstrassFactor_one_mul_pow] using
      (summable_norm_natCast_mul_logDerivWeierstrassFactorOneMul a m hm z).of_norm
  have hd : ∀ i, DifferentiableOn ℂ (fun w ↦ weierstrassFactor 1 (a i * w) ^ m i) Set.univ := by
    intro i
    fun_prop
  have ht := logDeriv_tprod_eq_tsum (f := fun i w ↦ weierstrassFactor 1 (a i * w) ^ m i)
    isOpen_univ (Set.mem_univ z) hne hd hs
    (hasProdLocallyUniformlyOn_weierstrassFactor_one_pow a m hm).multipliableLocallyUniformlyOn hp
  simpa only [logDeriv_weierstrassFactor_one_mul_pow] using ht

end Complex
