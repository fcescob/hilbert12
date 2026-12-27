/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.Analysis.Complex.CanonicalProduct.Divisor. -/
module

public import Mathlib
public import TauCeti.Analysis.Complex.CanonicalProduct.LogDeriv
public import TauCeti.Analysis.Complex.CanonicalProduct.Weighted

public section

open Complex Filter Metric Topology

open scoped BigOperators

namespace TauCeti

/-- The genus-one product over the support of the native whole-plane divisor,
with its natural multiplicities. -/
noncomputable def divisorProductOne (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∏' ρ : (MeromorphicOn.divisor f Set.univ).support,
    weierstrassFactor 1 ((ρ : ℂ)⁻¹ * z) ^ (MeromorphicOn.divisor f Set.univ ρ).toNat

/-- The defining native-support product formula. -/
theorem divisorProductOne_def (f : ℂ → ℂ) (z : ℂ) :
    divisorProductOne f z = ∏' ρ : (MeromorphicOn.divisor f Set.univ).support,
      weierstrassFactor 1 ((ρ : ℂ)⁻¹ * z) ^ (MeromorphicOn.divisor f Set.univ ρ).toNat := (rfl)

/-- The native divisor product as a function, in the form used by the generic product lemmas. -/
theorem divisorProductOne_eq (f : ℂ → ℂ) :
    divisorProductOne f = fun z ↦ ∏' ρ : (MeromorphicOn.divisor f Set.univ).support,
      weierstrassFactor 1 ((ρ : ℂ)⁻¹ * z) ^ (MeromorphicOn.divisor f Set.univ ρ).toNat :=
  funext (divisorProductOne_def f)

/-- Points of the divisor support are nonzero when `0` is off the support. -/
private theorem coe_ne_zero_of_mem_divisor_support {f : ℂ → ℂ}
    (h0 : (0 : ℂ) ∉ (MeromorphicOn.divisor f Set.univ).support)
    (ρ : (MeromorphicOn.divisor f Set.univ).support) : (ρ : ℂ) ≠ 0 :=
  fun heq ↦ h0 (heq ▸ ρ.property)

/-- Off the divisor support, no slope `ρ⁻¹` of the product is a root at `z`. -/
private theorem inv_mul_ne_one_of_notMem_divisor_support {f : ℂ → ℂ}
    (h0 : (0 : ℂ) ∉ (MeromorphicOn.divisor f Set.univ).support) {z : ℂ}
    (hz : z ∉ (MeromorphicOn.divisor f Set.univ).support)
    (ρ : (MeromorphicOn.divisor f Set.univ).support) : (ρ : ℂ)⁻¹ * z ≠ 1 := by
  intro heq
  rw [inv_mul_eq_one₀ (coe_ne_zero_of_mem_divisor_support h0 ρ)] at heq
  exact hz (heq ▸ ρ.property)

/-- Off the divisor support, the paired term is the logarithmic derivative of its factor. -/
private theorem logDerivWeierstrassFactorOneMul_inv_eq {f : ℂ → ℂ}
    (h0 : (0 : ℂ) ∉ (MeromorphicOn.divisor f Set.univ).support) {z : ℂ}
    (hz : z ∉ (MeromorphicOn.divisor f Set.univ).support)
    (ρ : (MeromorphicOn.divisor f Set.univ).support) :
    logDerivWeierstrassFactorOneMul ((ρ : ℂ)⁻¹) z = 1 / (z - ρ) + 1 / ρ :=
  logDerivWeierstrassFactorOneMul_inv (coe_ne_zero_of_mem_divisor_support h0 ρ)
    (by intro h; exact hz (h ▸ ρ.property))

/-- The native divisor product is normalized to one at the origin. -/
@[simp]
theorem divisorProductOne_zero (f : ℂ → ℂ) : divisorProductOne f 0 = 1 := by
  simp [divisorProductOne_def]

variable {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hf0 : f 0 ≠ 0)
  (hsum : Summable (fun ρ : (MeromorphicOn.divisor f Set.univ).support ↦
    ((MeromorphicOn.divisor f Set.univ ρ).toNat : ℝ) * ‖(ρ : ℂ)⁻¹‖ ^ 2))

include hsum in

/-- Weighted inverse-square summability makes the native divisor product entire. -/
@[fun_prop]
theorem differentiable_divisorProductOne : Differentiable ℂ (divisorProductOne f) :=
  differentiable_tprod_weierstrassFactor_one_pow _ _ hsum

include hsum in

/-- The genus-one divisor product has zero first derivative at the origin. -/
theorem deriv_divisorProductOne_zero : deriv (divisorProductOne f) 0 = 0 := by
  have h := logDeriv_tprod_weierstrassFactor_one_pow
    (fun ρ : (MeromorphicOn.divisor f Set.univ).support ↦ (ρ : ℂ)⁻¹)
    (fun ρ ↦ (MeromorphicOn.divisor f Set.univ ρ).toNat) hsum (z := 0) (by simp)
  rw [← divisorProductOne_eq, logDeriv_apply, divisorProductOne_zero, div_one] at h
  simpa [logDerivWeierstrassFactorOneMul_def] using h

include hf hf0 hsum in

/-- For an entire function nonzero at zero, the product has exactly its native divisor. -/
theorem divisor_divisorProductOne :
    MeromorphicOn.divisor (divisorProductOne f) Set.univ = MeromorphicOn.divisor f Set.univ := by
  have h0 := (hf.analyticAt 0).notMem_divisor_support_of_ne_zero (U := Set.univ) hf0
  have hfa : AnalyticOnNhd ℂ f Set.univ := fun z _ ↦ hf.analyticAt z
  ext z
  rw [divisorProductOne_eq, divisor_tprod_weierstrassFactor_one_inv_mul_pow
    (fun ρ ↦ (MeromorphicOn.divisor f Set.univ ρ).toNat)
    (by simpa only [norm_inv, inv_pow, div_eq_mul_inv] using hsum) h0 z]
  split_ifs with hz
  · exact Int.toNat_of_nonneg (MeromorphicOn.AnalyticOnNhd.divisor_nonneg hfa z)
  · exact (Function.notMem_support.mp hz).symm

end TauCeti

namespace TauCeti

/-- The classical paired divisor series is absolutely convergent at every point, using total
division at `ρ = 0` and `ρ = z`. -/
theorem summable_norm_natCast_divisor_mul_one_div_sub_add_one_div {f : ℂ → ℂ}
    (hsum : Summable (fun ρ : (MeromorphicOn.divisor f Set.univ).support ↦
      ((MeromorphicOn.divisor f Set.univ ρ).toNat : ℝ) * ‖(ρ : ℂ)⁻¹‖ ^ 2)) (z : ℂ) :
    Summable (fun ρ : (MeromorphicOn.divisor f Set.univ).support ↦
      ‖((MeromorphicOn.divisor f Set.univ ρ).toNat : ℂ) * (1 / (z - ρ) + 1 / ρ)‖) := by
  have hs := summable_norm_natCast_mul_logDerivWeierstrassFactorOneMul
    (fun ρ : (MeromorphicOn.divisor f Set.univ).support ↦ (ρ : ℂ)⁻¹)
    (fun ρ ↦ (MeromorphicOn.divisor f Set.univ ρ).toNat) hsum z
  refine hs.congr_cofinite ?_
  rw [Filter.EventuallyEq, Filter.eventually_cofinite]
  refine (((Set.finite_singleton (0 : ℂ)).union (Set.finite_singleton z)).preimage
    Subtype.coe_injective.injOn).subset fun ρ hρ ↦ ?_
  by_contra hnot
  simp only [Set.mem_preimage, Set.mem_union, Set.mem_singleton_iff, not_or] at hnot
  exact hρ (by rw [logDerivWeierstrassFactorOneMul_inv hnot.1 (Ne.symm hnot.2)])

section

variable {f : ℂ → ℂ} (h0 : (0 : ℂ) ∉ (MeromorphicOn.divisor f Set.univ).support)
  (hsum : Summable (fun ρ : (MeromorphicOn.divisor f Set.univ).support ↦
    ((MeromorphicOn.divisor f Set.univ ρ).toNat : ℝ) * ‖(ρ : ℂ)⁻¹‖ ^ 2))

include h0 hsum

/-- The logarithmic derivative of the native divisor product is its paired divisor series. -/
theorem logDeriv_divisorProductOne {z : ℂ}
    (hz : z ∉ (MeromorphicOn.divisor f Set.univ).support) :
    logDeriv (divisorProductOne f) z =
      ∑' ρ : (MeromorphicOn.divisor f Set.univ).support,
        ((MeromorphicOn.divisor f Set.univ ρ).toNat : ℂ) * (1 / (z - ρ) + 1 / ρ) := by
  have ht := logDeriv_tprod_weierstrassFactor_one_pow
    (fun ρ : (MeromorphicOn.divisor f Set.univ).support ↦ (ρ : ℂ)⁻¹)
    (fun ρ ↦ (MeromorphicOn.divisor f Set.univ ρ).toNat) hsum
    (fun ρ _ ↦ inv_mul_ne_one_of_notMem_divisor_support h0 hz ρ)
  rw [← divisorProductOne_eq] at ht
  rw [ht]
  exact tsum_congr fun ρ ↦ by rw [logDerivWeierstrassFactorOneMul_inv_eq h0 hz]

end

/-- Under weighted inverse-square summability, if all positive-multiplicity points of the
whole-plane divisor have bounded real part (`|ρ.re| ≤ B`), then the real-part series
`ρ ↦ m_ρ * Re (1 / ρ)` is summable on the divisor support. -/
theorem summable_divisor_toNat_mul_re_one_div {f : ℂ → ℂ}
    (hsum : Summable (fun ρ : (MeromorphicOn.divisor f Set.univ).support ↦
      ((MeromorphicOn.divisor f Set.univ ρ).toNat : ℝ) * ‖(ρ : ℂ)⁻¹‖ ^ 2))
    {B : ℝ} (hre : ∀ ρ : ℂ, 0 < MeromorphicOn.divisor f Set.univ ρ → |ρ.re| ≤ B) :
    Summable (fun ρ : (MeromorphicOn.divisor f Set.univ).support ↦
      ((MeromorphicOn.divisor f Set.univ ρ).toNat : ℝ) * (1 / (ρ : ℂ)).re) := by
  refine Summable.of_norm_bounded (hsum.mul_left (max B 0)) fun ρ ↦ ?_
  set m : ℕ := (MeromorphicOn.divisor f Set.univ ρ).toNat
  rcases eq_or_ne m 0 with hm | hm
  · simp [hm]
  · have hpos : 0 < MeromorphicOn.divisor f Set.univ ρ := by omega
    have hρ := (hre ρ hpos).trans (le_max_left B 0)
    calc ‖(m : ℝ) * (1 / (ρ : ℂ)).re‖
        = (m : ℝ) * (|(ρ : ℂ).re| / ‖(ρ : ℂ)‖ ^ 2) := by simp [inv_re, normSq_eq_norm_sq]
      _ ≤ (m : ℝ) * (max B 0 / ‖(ρ : ℂ)‖ ^ 2) := by gcongr
      _ = max B 0 * ((m : ℝ) * ‖(ρ : ℂ)⁻¹‖ ^ 2) := by
          simp only [norm_inv, inv_pow]
          ring

/-- Under weighted inverse-square summability, for every `s : ℂ` the unsubtracted real-part series
`ρ ↦ m_ρ * Re (1 / (s - ρ))` is summable on the divisor support if and only if
`ρ ↦ m_ρ * Re (1 / ρ)` is summable. -/
theorem summable_divisor_toNat_mul_re_one_div_sub_iff {f : ℂ → ℂ}
    (hsum : Summable (fun ρ : (MeromorphicOn.divisor f Set.univ).support ↦
      ((MeromorphicOn.divisor f Set.univ ρ).toNat : ℝ) * ‖(ρ : ℂ)⁻¹‖ ^ 2)) (s : ℂ) :
    Summable (fun ρ : (MeromorphicOn.divisor f Set.univ).support ↦
      ((MeromorphicOn.divisor f Set.univ ρ).toNat : ℝ) * (1 / (s - ρ)).re) ↔
    Summable (fun ρ : (MeromorphicOn.divisor f Set.univ).support ↦
      ((MeromorphicOn.divisor f Set.univ ρ).toNat : ℝ) * (1 / (ρ : ℂ)).re) := by
  have hpair := (Complex.hasSum_re
    (summable_norm_natCast_divisor_mul_one_div_sub_add_one_div hsum s).of_norm.hasSum).summable
  exact ⟨fun hsub ↦ (hpair.sub hsub).congr fun ρ ↦ by simp; ring,
    fun hinv ↦ (hpair.sub hinv).congr fun ρ ↦ by simp; ring⟩

end TauCeti
