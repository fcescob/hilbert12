/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.Analysis.Complex.LocalLogDeriv. -/
module

public import Mathlib
public import TauCeti.Analysis.Complex.BorelCaratheodory
public import TauCeti.Analysis.Complex.DivisorFactorization
public import TauCeti.Analysis.Complex.JensenFormula
public import TauCeti.Analysis.Meromorphic.FactorizedRational

public section

open Metric MeromorphicOn Filter Topology Set

namespace AnalyticOnNhd

variable {f : ℂ → ℂ} {z₀ : ℂ} {r R : ℝ}

open Complex

open scoped ComplexConjugate

private lemma logDeriv_sub_finsum_divisor_eq_logDeriv_cofactor {z : ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall z₀ R)) (hrR : r ≤ R)
    (hz : z ∈ closedBall z₀ r) (hfz : f z ≠ 0) :
    logDeriv f z - ∑ᶠ ρ, (divisor f (closedBall z₀ r) ρ : ℂ) / (z - ρ) =
      logDeriv (toMeromorphicNFOn
        ((∏ᶠ ρ, (· - ρ) ^ divisor f (closedBall z₀ r) ρ)⁻¹ • f)
        (divisor f (closedBall z₀ r)).support) z := by
  classical
  have hzR : z ∈ closedBall z₀ R := closedBall_subset_closedBall hrR hz
  let D := divisor f (closedBall z₀ r)
  obtain ⟨hG, hG0, hglobal, _⟩ := hf.finprod_zpow_factorization hrR ⟨z, hzR, hfz⟩
  have hfin : D.support.Finite := D.finiteSupport (isCompact_closedBall _ _)
  have hDz : D z = 0 := (hf z hzR).divisor_apply_eq_zero hfz
  have h := Function.FactorizedRational.logDeriv_sub_sum_eq hfin hDz
    (hG z hzR).differentiableAt (hG0 z hz) (.of_eq (funext fun w ↦ congrFun hglobal w))
  rw [← finsum_eq_sum_of_support_subset (fun ρ ↦ (D ρ : ℂ) / (z - ρ))
    (s := hfin.toFinset)
    (fun ρ hρ ↦ hfin.mem_toFinset.mpr fun hzero ↦ hρ (by simp [hzero]))] at h
  simpa only [D] using h

private lemma exists_factor_logDeriv_eq {z : ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall z₀ R)) (hrR : r ≤ R)
    (hz : ‖z - z₀‖ < r) (hfz : f z ≠ 0) :
    let D := divisor f (closedBall z₀ r)
    ∃ (G : ℂ → ℂ) (hfin : D.support.Finite), (∀ ρ, 0 ≤ D ρ) ∧
      (∀ w : ℂ, (∏ᶠ ρ, (· - ρ) ^ D ρ) w = ∏ ρ ∈ hfin.toFinset, (w - ρ) ^ D ρ) ∧
      AnalyticOnNhd ℂ G (closedBall z₀ R) ∧
      (∀ w ∈ closedBall z₀ r, G w ≠ 0) ∧
      (∀ w ∈ closedBall z₀ R,
        f w = (∏ᶠ ρ, (· - ρ) ^ divisor f (closedBall z₀ r) ρ) w * G w) ∧
      logDeriv f z - ∑ᶠ ρ, (divisor f (closedBall z₀ r) ρ : ℂ) / (z - ρ) =
        logDeriv G z := by
  classical
  have hzb : z ∈ ball z₀ r := by rwa [mem_ball, dist_eq_norm]
  have hzR : z ∈ ball z₀ R := ball_subset_ball hrR hzb
  let D := divisor f (closedBall z₀ r)
  let G := toMeromorphicNFOn ((∏ᶠ ρ, (· - ρ) ^ D ρ)⁻¹ • f) D.support
  obtain ⟨hG, hG0, hglobal, _⟩ := hf.finprod_zpow_factorization hrR
    ⟨z, ball_subset_closedBall hzR, hfz⟩
  have hfG : ∀ w ∈ closedBall z₀ R,
      f w = (∏ᶠ ρ, (· - ρ) ^ D ρ) w * G w := fun w _ ↦ by
    exact congrFun hglobal w
  have hfin : D.support.Finite := D.finiteSupport (isCompact_closedBall _ _)
  have hD (ρ : ℂ) : 0 ≤ D ρ := (hf.mono (closedBall_subset_closedBall hrR)).divisor_nonneg ρ
  exact ⟨G, hfin, hD, Function.FactorizedRational.finprod_apply_eq_prod hfin, hG, hG0, hfG,
    logDeriv_sub_finsum_divisor_eq_logDeriv_cofactor hf hrR (ball_subset_closedBall hzb) hfz⟩

/-- **Landau's local logarithmic-derivative lemma.** Let `f` be analytic on `closedBall z₀ R`
with `‖f w‖ ≤ M ‖f z₀‖` on `sphere z₀ R`, and let `2 r ≤ R`. At every `z` with
`‖z - z₀‖ < r` and `f z ≠ 0`, the logarithmic derivative of `f` differs from `∑ m_ρ / (z - ρ)`
over the zeros `ρ` in `closedBall z₀ r`, with multiplicities `m_ρ` given by the divisor, by at
most `4 (r + ‖z - z₀‖) / (r - ‖z - z₀‖) ^ 2 * log M`. -/
theorem norm_logDeriv_sub_finsum_divisor_le_of_two_mul_le (hf : AnalyticOnNhd ℂ f (closedBall z₀ R))
    (hrR : 2 * r ≤ R) {M : ℝ}
    (hM : ∀ w ∈ sphere z₀ R, ‖f w‖ ≤ M * ‖f z₀‖) {z : ℂ} (hz : ‖z - z₀‖ < r) (hfz : f z ≠ 0) :
    ‖logDeriv f z - ∑ᶠ ρ, (divisor f (closedBall z₀ r) ρ : ℂ) / (z - ρ)‖ ≤
      4 * (r + ‖z - z₀‖) / (r - ‖z - z₀‖) ^ 2 * Real.log M := by
  classical
  have hr : 0 < r := (norm_nonneg _).trans_lt hz
  have hR : 0 < R := by linarith
  have hz₀R : z₀ ∈ closedBall z₀ R := mem_closedBall_self hR.le
  -- Factor `f = P G` on `closedBall z₀ R`, with `P` the product over the zeros in
  -- `closedBall z₀ r` and `G` zero-free there.
  obtain ⟨G, hfin, hD', hPs, hG, hG0, hfG, hlogf⟩ := exists_factor_logDeriv_eq hf
    (by linarith) hz hfz
  set D' := divisor f (closedBall z₀ r)
  set P : ℂ → ℂ := ∏ᶠ ρ, (· - ρ) ^ D' ρ
  have hfPG (w : ℂ) (hw : w ∈ closedBall z₀ R) : f w = P w * G w := by
    simpa only [P, D'] using hfG w hw
  -- On the outer sphere each factor of `P` is at least as large as at the centre, so the maximum
  -- modulus principle bounds `G` by `M ‖G z₀‖`.
  have hdist (w : ℂ) (hw : w ∈ sphere z₀ R) (ρ : ℂ) (hρ : ρ ∈ hfin.toFinset) :
      ‖z₀ - ρ‖ ≤ ‖w - ρ‖ ∧ 0 < ‖w - ρ‖ := by
    have h1 : ‖ρ - z₀‖ ≤ r := by
      simpa [dist_eq_norm] using D'.supportWithinDomain (hfin.mem_toFinset.1 hρ)
    have h2 : ‖w - z₀‖ = R := by simpa [dist_eq_norm] using hw
    have h3 : ‖w - z₀‖ ≤ ‖w - ρ‖ + ‖ρ - z₀‖ := norm_sub_le_norm_sub_add_norm_sub w ρ z₀
    rw [norm_sub_rev]
    constructor <;> linarith
  have hGle (w : ℂ) (hw : w ∈ closedBall z₀ R) : ‖G w‖ ≤ M * ‖G z₀‖ := by
    refine Complex.norm_le_of_forall_mem_sphere_norm_mul_le (P := P) hR
      (hG.differentiableOn.diffContOnCl_ball Subset.rfl) (fun u hu ↦ ?_) (fun u hu ↦ ?_)
      (fun u hu ↦ ?_) hw
    · rw [hPs]
      exact Finset.prod_ne_zero_iff.2 fun ρ hρ ↦ zpow_ne_zero _ (norm_pos_iff.1 (hdist u hu ρ hρ).2)
    · simp only [hPs, norm_prod, norm_zpow]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
        fun ρ hρ ↦ zpow_le_zpow_left₀ (hD' ρ) (norm_nonneg _) (hdist u hu ρ hρ).1
    · rw [← hfPG u (sphere_subset_closedBall hu), ← hfPG z₀ hz₀R]
      exact hM u hu
  rw [hlogf]
  exact Complex.norm_logDeriv_le_of_forall_mem_ball_norm_le_mul
    (hG.differentiableOn.mono (ball_subset_closedBall.trans
      (closedBall_subset_closedBall (by linarith))))
    (fun w hw ↦ hG0 w (ball_subset_closedBall hw))
    (fun w hw ↦ hGle w (closedBall_subset_closedBall (by linarith)
      (ball_subset_closedBall hw))) hz

/-- **Landau's local logarithmic-derivative lemma** in the classical normalization. Let `f` be
analytic on `closedBall z₀ R` with `0 < R` and `‖f w‖ ≤ M ‖f z₀‖` on `sphere z₀ R`.
At every `z` with `‖z - z₀‖ ≤ R / 4` and `f z ≠ 0`, the logarithmic derivative of `f` differs
from `∑ m_ρ / (z - ρ)` over the zeros `ρ` in `closedBall z₀ (R / 2)`, with multiplicities `m_ρ`
given by the divisor, by at most `48 / R * log M`. This is
`AnalyticOnNhd.norm_logDeriv_sub_finsum_divisor_le_of_two_mul_le` with `r = R / 2`. -/
theorem norm_logDeriv_sub_finsum_divisor_half_le (hf : AnalyticOnNhd ℂ f (closedBall z₀ R))
    (hR : 0 < R) {M : ℝ} (hM : ∀ w ∈ sphere z₀ R, ‖f w‖ ≤ M * ‖f z₀‖)
    {z : ℂ} (hz : ‖z - z₀‖ ≤ R / 4) (hfz : f z ≠ 0) :
    ‖logDeriv f z - ∑ᶠ ρ, (divisor f (closedBall z₀ (R / 2)) ρ : ℂ) / (z - ρ)‖ ≤
      48 / R * Real.log M := by
  have hz₀ := DiffContOnCl.ne_zero_of_forall_mem_sphere_norm_le_mul
    (hf.differentiableOn.diffContOnCl_ball Subset.rfl) hM
    (by simpa [mem_closedBall, dist_eq_norm] using hz.trans (by linarith : R / 4 ≤ R)) hfz
  have hM1 : 1 ≤ M :=
    (hf.differentiableOn.diffContOnCl_ball Subset.rfl).one_le_of_forall_mem_sphere_norm_le_mul
      hR hz₀ hM
  refine (hf.norm_logDeriv_sub_finsum_divisor_le_of_two_mul_le
    (by linarith) hM (by linarith) hfz).trans
    (mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg hM1))
  calc 4 * (R / 2 + ‖z - z₀‖) / (R / 2 - ‖z - z₀‖) ^ 2
      ≤ 4 * (R / 2 + R / 4) / (R / 2 - R / 4) ^ 2 := by
        have h4 : 0 < R / 2 - R / 4 := by linarith
        gcongr
    _ = 48 / R := by
        field_simp
        ring

end AnalyticOnNhd
