/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex, The Tau Ceti contributors
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.Analysis.Complex.BorelCaratheodory. -/
module

public import Mathlib
public import TauCeti.Analysis.Complex.BranchLogRoot
public import TauCeti.Analysis.Complex.Liouville
public import TauCeti.Analysis.Complex.MeanValue

public section

open Complex Filter Bornology Topology Asymptotics

section DerivBound

open Metric Real ComplexConjugate

namespace Complex

variable {f : ℂ → ℂ} {c z : ℂ} {ρ : ℝ} {k : ℕ}

/-- Against the Cauchy kernel `(w - c) / (w - z) ^ (k + 1)` with `k ≥ 1`, a holomorphic `f` has
the same circle average as `-2 (M - re f)`, for every real `M`: write `f = 2 re f - conj f`. -/
private theorem circleAverage_div_sub_pow_mul_eq_neg_two_mul (hf : DiffContOnCl ℂ f (ball c ρ))
    (hk : 1 ≤ k) (hz : z ∈ ball c ρ) (M : ℝ) :
    circleAverage (fun w ↦ (w - c) / (w - z) ^ (k + 1) * f w) c ρ =
      -2 * circleAverage (fun w ↦ (w - c) / (w - z) ^ (k + 1) * ((M - (f w).re : ℝ) : ℂ)) c ρ := by
  have hρ : 0 < ρ := dist_nonneg.trans_lt (mem_ball.mp hz)
  have hKs := continuousOn_div_sub_pow_sphere (k := k) hz
  have hfs : ContinuousOn f (sphere c |ρ|) := by
    rw [abs_of_pos hρ]
    exact hf.continuousOn_ball.mono sphere_subset_closedBall
  set K : ℂ → ℂ := fun w ↦ (w - c) / (w - z) ^ (k + 1)
  set G : ℂ → ℂ := fun w ↦ K w * ((M - (f w).re : ℝ) : ℂ)
  have hdecomp : (fun w ↦ K w * f w) =
      fun w ↦ (-2 : ℂ) • G w - K w * conj (f w - 2 * (M : ℂ)) := by
    ext w
    have := add_conj (f w)
    push_cast at this
    simp only [G, smul_eq_mul, map_sub, map_mul, map_ofNat, conj_ofReal, ofReal_sub]
    linear_combination K w * this
  have h₁ : CircleIntegrable (fun w ↦ (-2 : ℂ) • G w) c ρ :=
    ((hKs.mul (continuous_ofReal.comp_continuousOn (continuousOn_const.sub
      (continuous_re.comp_continuousOn hfs)))).const_smul (-2 : ℂ)).circleIntegrable'
  have h₂ : CircleIntegrable (fun w ↦ K w * conj (f w - 2 * (M : ℂ))) c ρ :=
    (hKs.mul (continuous_conj.comp_continuousOn (hfs.sub continuousOn_const))).circleIntegrable'
  have h₃ : DiffContOnCl ℂ (fun w ↦ f w - 2 * (M : ℂ)) (ball c ρ) := hf.sub diffContOnCl_const
  rw [hdecomp, circleAverage_fun_sub h₁ h₂, circleAverage_fun_smul, smul_eq_mul,
    h₃.circleAverage_div_sub_pow_mul_conj_eq_zero hk hz, sub_zero]

/-- **Derivative form of the Borel–Carathéodory inequality on a closed disc.** Let `f` be
holomorphic on `ball c ρ` and continuous on its closure, with `re (f w) ≤ M` on `sphere c ρ`. For
`k ≥ 1` and `z ∈ ball c ρ`,
`‖f^{(k)}(z)‖ ≤ 2 k! ρ (M - re (f c)) / (ρ - ‖z - c‖) ^ (k + 1)`. -/
theorem norm_iteratedDeriv_le_of_forall_mem_sphere_re_le {M : ℝ}
    (hf : DiffContOnCl ℂ f (ball c ρ)) (hM : ∀ w ∈ sphere c ρ, (f w).re ≤ M) (hk : 1 ≤ k)
    (hz : z ∈ ball c ρ) :
    ‖iteratedDeriv k f z‖ ≤ 2 * k.factorial * ρ * (M - (f c).re) / (ρ - ‖z - c‖) ^ (k + 1) := by
  have hzc : ‖z - c‖ < ρ := by simpa [dist_eq_norm] using hz
  have hρ : 0 < ρ := (norm_nonneg _).trans_lt hzc
  have hfs : ContinuousOn f (sphere c |ρ|) := by
    rw [abs_of_pos hρ]
    exact hf.continuousOn_ball.mono sphere_subset_closedBall
  have hKs := continuousOn_div_sub_pow_sphere (k := k) hz
  set K : ℂ → ℂ := fun w ↦ (w - c) / (w - z) ^ (k + 1)
  set B : ℝ := ρ / (ρ - ‖z - c‖) ^ (k + 1)
  -- On the circle, `‖w - z‖ ≥ ρ - ‖z - c‖ > 0`, so `‖K w‖ ≤ B`.
  have hKB (w : ℂ) (hw : w ∈ sphere c ρ) : ‖K w‖ ≤ B := by
    have hwc : ‖w - c‖ = ρ := by simpa [dist_eq_norm] using hw
    simp only [K, B, norm_div, norm_pow, hwc]
    have : 0 < ρ - ‖z - c‖ := sub_pos.2 hzc
    gcongr
    linarith [norm_sub_le_norm_sub_add_norm_sub w z c]
  -- The mean value property for `M - f` gives the average of `M - re f`.
  have hmean : circleAverage (fun w ↦ M - (f w).re) c ρ = M - (f c).re := by
    have hMf : DiffContOnCl ℂ (fun w ↦ (M : ℂ) - f w) (ball c |ρ|) := by
      rw [abs_of_pos hρ]
      exact diffContOnCl_const.sub hf
    have := reCLM.circleAverage_comp_comm
      (continuousOn_const.sub hfs).circleIntegrable' (f := fun w ↦ (M : ℂ) - f w) (c := c)
    rw [hMf.circleAverage] at this
    simpa [Function.comp_def] using this
  -- Since `M - re f ≥ 0` on the circle, the average against `K` is at most `B` times its mean.
  have hGle :
      ‖circleAverage (fun w ↦ K w * ((M - (f w).re : ℝ) : ℂ)) c ρ‖ ≤ B * (M - (f c).re) := by
    refine norm_circleAverage_le_circleAverage_norm.trans ?_
    rw [← hmean, ← smul_eq_mul, ← circleAverage_fun_smul]
    refine circleAverage_mono ?_ ?_ fun w hw ↦ ?_
    · exact (hKs.mul (continuous_ofReal.comp_continuousOn (continuousOn_const.sub
        (continuous_re.comp_continuousOn hfs)))).norm.circleIntegrable'
    · exact (by fun_prop :
        ContinuousOn (fun w ↦ B • (M - (f w).re)) (sphere c |ρ|)).circleIntegrable'
    · rw [abs_of_pos hρ] at hw
      have hMw : 0 ≤ M - (f w).re := sub_nonneg.2 (hM w hw)
      simp only [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg hMw, smul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hKB w hw) hMw
  rw [hf.iteratedDeriv_eq_factorial_smul_circleAverage k hz]
  simp only [smul_eq_mul]
  rw [circleAverage_div_sub_pow_mul_eq_neg_two_mul hf hk hz M, norm_mul, norm_mul, norm_natCast,
    norm_neg, norm_ofNat]
  calc (k.factorial : ℝ) * (2 * ‖circleAverage (fun w ↦ K w * ((M - (f w).re : ℝ) : ℂ)) c ρ‖)
      ≤ k.factorial * (2 * (B * (M - (f c).re))) := by gcongr
    _ = 2 * k.factorial * ρ * (M - (f c).re) / (ρ - ‖z - c‖) ^ (k + 1) := by
      simp only [B]
      ring

/-- **Derivative form of the Borel–Carathéodory inequality.** Let `f` be holomorphic on
`ball c R` with `re (f w) ≤ M` there. For `k ≥ 1`, `r < R` and `‖z - c‖ ≤ r`,
`‖f^{(k)}(z)‖ ≤ 2 k! R (M - re (f c)) / (R - r) ^ (k + 1)`.

The bound is sharp: for `M > 0`, the function `w ↦ -2 M (w - c) / (R - (w - c))` has real part
below `M` on `ball c R`, vanishes at `c`, and attains the bound at `z = c + r` for every `k`. -/
theorem norm_iteratedDeriv_le_borelCaratheodory {R M r : ℝ}
    (hf : DifferentiableOn ℂ f (ball c R)) (hM : ∀ w ∈ ball c R, (f w).re ≤ M) (hk : 1 ≤ k)
    (hrR : r < R) (hz : ‖z - c‖ ≤ r) :
    ‖iteratedDeriv k f z‖ ≤ 2 * k.factorial * R * (M - (f c).re) / (R - r) ^ (k + 1) := by
  have hR : 0 < R := (norm_nonneg _).trans_lt (hz.trans_lt hrR)
  have hA : 0 ≤ M - (f c).re := sub_nonneg.2 (hM c (mem_ball_self hR))
  -- The bound on every circle of radius `ρ ∈ (r, R)`, then `ρ → R`.
  have hbound (ρ : ℝ) (hρ : ρ ∈ Set.Ioo r R) :
      ‖iteratedDeriv k f z‖ ≤ 2 * k.factorial * ρ * (M - (f c).re) / (ρ - r) ^ (k + 1) := by
    have hzρ : z ∈ ball c ρ := mem_ball_iff_norm.2 (hz.trans_lt hρ.1)
    refine (norm_iteratedDeriv_le_of_forall_mem_sphere_re_le
      (hf.diffContOnCl_ball (closedBall_subset_ball hρ.2))
      (fun w hw ↦ hM w (closedBall_subset_ball hρ.2 (sphere_subset_closedBall hw))) hk
      hzρ).trans ?_
    have hρr : 0 < ρ - r := sub_pos.2 hρ.1
    have hnum : 0 ≤ 2 * (k.factorial : ℝ) * ρ * (M - (f c).re) := by
      have : 0 ≤ ρ := ((norm_nonneg _).trans hz).trans hρ.1.le
      positivity
    exact div_le_div_of_nonneg_left hnum (pow_pos hρr _)
      (pow_le_pow_left₀ hρr.le (by linarith) _)
  have hlim : Tendsto (fun ρ ↦ 2 * k.factorial * ρ * (M - (f c).re) / (ρ - r) ^ (k + 1))
      (𝓝[<] R) (𝓝 (2 * k.factorial * R * (M - (f c).re) / (R - r) ^ (k + 1))) := by
    have h₁ : ContinuousAt (fun ρ : ℝ ↦ 2 * (k.factorial : ℝ) * ρ * (M - (f c).re)) R := by
      fun_prop
    have h₂ : ContinuousAt (fun ρ : ℝ ↦ (ρ - r) ^ (k + 1)) R := by fun_prop
    exact (h₁.div h₂ (pow_ne_zero _ (sub_pos.2 hrR).ne')).tendsto.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (eventually_of_mem (Ioo_mem_nhdsLT hrR) hbound)

end Complex

/-- **Derivative bound from a one-sided real-part bound.** Let `g` be holomorphic on
`ball z₀ r` with `g z₀ = 0` and `re (g w) ≤ A` there. Then at every `z` with
`‖z - z₀‖ < r`, `‖deriv g z‖ ≤ 4 (r + ‖z - z₀‖) / (r - ‖z - z₀‖) ^ 2 * A`. This is a weakened
`k = 1` case of `Complex.norm_iteratedDeriv_le_borelCaratheodory`. -/
theorem Complex.norm_deriv_le_of_forall_mem_ball_re_le {g : ℂ → ℂ} {z₀ : ℂ} {r A : ℝ}
    (hg : DifferentiableOn ℂ g (ball z₀ r)) (hg₀ : g z₀ = 0)
    (hre : ∀ w ∈ ball z₀ r, (g w).re ≤ A) {z : ℂ} (hz : ‖z - z₀‖ < r) :
    ‖deriv g z‖ ≤ 4 * (r + ‖z - z₀‖) / (r - ‖z - z₀‖) ^ 2 * A := by
  have hA : 0 ≤ A := by
    simpa [hg₀] using hre z₀ (mem_ball_self ((norm_nonneg _).trans_lt hz))
  have h := Complex.norm_iteratedDeriv_le_borelCaratheodory hg hre le_rfl hz le_rfl
  rw [iteratedDeriv_one, hg₀, zero_re, sub_zero, Nat.factorial_one, Nat.cast_one] at h
  refine h.trans ?_
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by nlinarith [norm_nonneg (z - z₀)]) (by positivity)

/-- A nonvanishing holomorphic function on an open disc with relative norm bound `M` has
logarithmic derivative bounded by `4 (r + ‖z-z₀‖) / (r - ‖z-z₀‖)² log M` inside the disc.
No condition on its boundary or exterior values is required. -/
theorem Complex.norm_logDeriv_le_of_forall_mem_ball_norm_le_mul {B : ℂ → ℂ} {z₀ z : ℂ} {r M : ℝ}
    (hB : DifferentiableOn ℂ B (ball z₀ r))
    (hB0 : ∀ w ∈ ball z₀ r, B w ≠ 0)
    (hM : ∀ w ∈ ball z₀ r, ‖B w‖ ≤ M * ‖B z₀‖)
    (hz : ‖z - z₀‖ < r) :
    ‖logDeriv B z‖ ≤ 4 * (r + ‖z - z₀‖) / (r - ‖z - z₀‖) ^ 2 * Real.log M := by
  have hr : 0 < r := (norm_nonneg _).trans_lt hz
  have hzb : z ∈ ball z₀ r := by rwa [mem_ball, dist_eq_norm]
  have hBz₀ : B z₀ ≠ 0 := hB0 z₀ (mem_ball_self hr)
  have hMpos : 0 < M := by
    have hc := hM z₀ (mem_ball_self hr)
    have hn := norm_pos_iff.mpr hBz₀
    nlinarith
  obtain ⟨L, hLd, hL⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp (U := ball z₀ r)
    ((convex_ball z₀ r).isSimplyConnected ⟨z₀, mem_ball_self hr⟩) isOpen_ball
    (hB.div_const (B z₀))
    (fun ⟨w, hw, h0⟩ ↦ div_ne_zero (hB0 w hw) hBz₀ h0)
  let H : ℂ → ℂ := fun w ↦ L w - L z₀
  have hre (w : ℂ) (hw : w ∈ ball z₀ r) : (H w).re ≤ Real.log M := by
    have hexp : exp (H w) = B w / B z₀ := by
      have h₁ := hL hw
      have h₂ := hL (mem_ball_self hr)
      simp only [Function.comp_apply, div_self hBz₀] at h₁ h₂
      simp [H, Complex.exp_sub, h₁, h₂]
    rw [Real.le_log_iff_exp_le hMpos, ← Complex.norm_exp, hexp, norm_div,
      div_le_iff₀ (norm_pos_iff.2 hBz₀)]
    exact hM w hw
  have hlogB : deriv H z = logDeriv B z := by
    simp only [H, deriv_sub_const]
    rw [TauCeti.deriv_eq_logDeriv_of_eqOn_exp_comp isOpen_ball hLd hL hzb]
    simp only [div_eq_mul_inv]
    exact logDeriv_mul_const z _ (inv_ne_zero hBz₀)
  rw [← hlogB]
  exact Complex.norm_deriv_le_of_forall_mem_ball_re_le (hLd.sub_const _)
    (sub_self _) hre hz

end DerivBound
