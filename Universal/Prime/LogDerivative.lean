import Universal.Prime.Completion
import Universal.Prime.GammaData
import Universal.Prime.PrimeSeries

noncomputable section
namespace TorsionFields.PrimeEstimate
open TauCeti.LFunctions NumberField NumberField.InfinitePlace Complex Filter Module
open scoped Topology

private lemma diff_gammaR {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ Gammaℝ s := by
  have h : 0 < (s/2).re := by rw [div_ofNat_re]; positivity
  rw [show Gammaℝ = fun z : ℂ => (Real.pi : ℂ)^(-z/2) * Gamma (z/2) from funext Gammaℝ_def]
  exact DifferentiableAt.mul
    ((by fun_prop : DifferentiableAt ℂ (fun z : ℂ => -z/2) s).const_cpow
      (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero)))
    ((differentiableAt_Gamma _ (ne_neg_natCast_of_re_pos h)).comp s (by fun_prop))

private lemma diff_gammaC {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ Gammaℂ s := by
  have h : (2:ℂ) * Real.pi ≠ 0 := by simp [Real.pi_ne_zero]
  rw [show Gammaℂ = fun z : ℂ => 2 * ((2:ℂ)*Real.pi)^(-z) * Gamma z from funext Gammaℂ_def]
  exact DifferentiableAt.mul (DifferentiableAt.const_mul
    ((by fun_prop : DifferentiableAt ℂ (fun z : ℂ => -z) s).const_cpow (Or.inl h)) _)
    (differentiableAt_Gamma _ (ne_neg_natCast_of_re_pos hs))

variable (K : Type) [Field K] [NumberField K]

/-- On the half-plane of absolute convergence, substitute the Dirichlet series
before differentiating; no derivative identity across a pole is needed. -/
theorem logDeriv_xi {s : ℂ} (hs : 1 < s.re) :
    logDeriv (xi K) s = s⁻¹ + (s-1)⁻¹ + (logDisc K : ℂ) / 2 +
      (nrRealPlaces K : ℂ) * logDeriv Gammaℝ s + (nrComplexPlaces K : ℂ) * logDeriv Gammaℂ s +
      logDeriv (dedekindZeta K) s := by
  let D := ((|discr K| : ℤ) : ℂ)
  let U (z : ℂ) := D ^ (z / 2)
  let R (z : ℂ) := Gammaℝ z ^ nrRealPlaces K
  let C (z : ℂ) := Gammaℂ z ^ nrComplexPlaces K
  have hd : D ≠ 0 := Int.cast_ne_zero.mpr (abs_ne_zero.mpr (discr_ne_zero K))
  have h0 := ne_zero_of_re_pos (zero_lt_one.trans hs)
  have h1 : s ≠ 1 := by rintro rfl; simp at hs
  have hu : U s ≠ 0 := cpow_ne_zero_iff.mpr (.inl hd)
  have hr : R s ≠ 0 := pow_ne_zero _ (Gammaℝ_ne_zero_of_re_pos (zero_lt_one.trans hs))
  have hc : C s ≠ 0 := pow_ne_zero _ (Gammaℂ_ne_zero_of_re_pos (zero_lt_one.trans hs))
  have hdU : DifferentiableAt ℂ U s :=
    (by fun_prop : DifferentiableAt ℂ (fun z : ℂ => z/2) s).const_cpow (.inl hd)
  have hdR : DifferentiableAt ℂ R s := (diff_gammaR (zero_lt_one.trans hs)).pow _
  have hdC : DifferentiableAt ℂ C s := (diff_gammaC (zero_lt_one.trans hs)).pow _
  have he : ∀ᶠ z : ℂ in 𝓝 s, 1 < z.re := continuous_re.continuousAt.eventually (eventually_gt_nhds hs)
  have hz : dedekindZetaC K =ᶠ[𝓝 s] dedekindZeta K := he.mono fun _ => dedekindZetaC_eq_dedekindZeta K
  have hdZ := (analyticAt_dedekindZetaC K h1).differentiableAt
  have hZ : dedekindZetaC K s ≠ 0 := dedekindZetaC_ne_zero_of_one_le_re K hs.le h1
  have hx : xi K =ᶠ[𝓝 s] fun z => z*(z-1)*(U z * R z * C z * dedekindZetaC K z) := by
    filter_upwards [he,hz] with z hzs heq
    have hz1 : z ≠ 1 := by rintro rfl; simp at hzs
    rw [xi,toMeromorphicNFOn_mul_completedDedekindZeta_eq K
      (ne_zero_of_re_pos (zero_lt_one.trans hzs)) hz1,completedDedekindZeta_eq_mul_dedekindZeta K hzs,heq]
  have hsub : logDeriv (fun z : ℂ => z-1) s = (s-1)⁻¹ := by simp [logDeriv_apply]
  have hlog : log D = (logDisc K : ℂ) := by
    rw [logDisc,ofReal_log (Nat.cast_nonneg _),ofReal_natCast,← Int.cast_natCast,Int.natCast_natAbs]
  have hpow : logDeriv U s = (logDisc K : ℂ) / 2 := by
    have h := logDeriv_comp (f := fun z : ℂ => D ^ z) (g := fun z : ℂ => z/2)
      (differentiableAt_id.const_cpow (.inl hd)) (by fun_prop) (x := s)
    simpa [U,Function.comp_def,logDeriv_const_cpow hd,hlog,div_eq_mul_inv] using h
  have hne := sub_ne_zero.mpr h1
  rw [(logDeriv_congr_nhds hx).eq_of_nhds,
    logDeriv_fun_mul (f := fun z => z*(z-1)) (g := fun z => U z * R z * C z * dedekindZetaC K z) s
      (mul_ne_zero h0 hne) (mul_ne_zero (mul_ne_zero (mul_ne_zero hu hr) hc) hZ) (by fun_prop)
      (((hdU.mul hdR).mul hdC).mul hdZ),
    logDeriv_fun_mul (f := fun z => z) (g := fun z => z-1) s h0 hne (by fun_prop) (by fun_prop),
    logDeriv_fun_mul (f := fun z => U z * R z * C z) (g := dedekindZetaC K) s
      (mul_ne_zero (mul_ne_zero hu hr) hc) hZ ((hdU.mul hdR).mul hdC) hdZ,
    logDeriv_fun_mul (f := fun z => U z * R z) (g := C) s (mul_ne_zero hu hr) hc (hdU.mul hdR) hdC,
    logDeriv_fun_mul (f := U) (g := R) s hu hr hdU hdR,
    logDeriv_id', one_div, hsub, hpow, (logDeriv_congr_nhds hz).eq_of_nhds]
  unfold R C
  rw [logDeriv_fun_pow (diff_gammaR (zero_lt_one.trans hs)),
    logDeriv_fun_pow (diff_gammaC (zero_lt_one.trans hs))]
  ring

theorem logDeriv_xi_le : (logDeriv (xi K) (3/2)).re ≤ zeroBudget (logDisc K) (finrank ℚ K) := by
  have hR := mul_le_mul_of_nonneg_left gammaReal_bound (Nat.cast_nonneg (nrRealPlaces K))
  have hC := mul_le_mul_of_nonneg_left gammaComplex_bound (Nat.cast_nonneg (nrComplexPlaces K))
  have hd : (nrRealPlaces K : ℝ) + 2 * nrComplexPlaces K = finrank ℚ K := by
    exact_mod_cast card_add_two_mul_card_eq_rank K
  rw [logDeriv_xi K (by norm_num),zeroBudget]
  norm_num [mul_re,inv_re,normSq_apply]
  linarith only [hR,hC,hd,logDeriv_dedekindZeta_nonpos K]

end TorsionFields.PrimeEstimate
