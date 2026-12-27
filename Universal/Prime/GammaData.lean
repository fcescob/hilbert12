import Universal.Prime.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.LogDeriv

namespace TorsionFields.PrimeEstimate
open Complex

private lemma not_real_pole {s : ℂ} (hs : 0 < s.re) (n : ℕ) : s ≠ -(2 * n) := by
  simpa using ne_neg_natCast_of_re_pos hs (2 * n)

/-- Subtracting the Gauss series cancels both the harmonic terms and Euler's constant.
The scale `a` gives the spacing of the poles of the archimedean factor. -/
private lemma scaled_digamma_diff {s : ℂ} (hs : 0 < s.re) {a : ℕ} (ha : 0 < a) :
    digamma (s / a) / a - digamma ((3 / 2) / a) / a = -(gammaFam a).eval s := by
  have hs' : 0 < (s / a).re := by rw [div_natCast_re]; positivity
  have ht' : 0 < ((3 / 2 : ℂ) / a).re := by rw [div_natCast_re]; norm_num; positivity
  have h := ((hasSum_gaussSeries (ne_neg_natCast_of_re_pos ht')).sub
    (hasSum_gaussSeries (ne_neg_natCast_of_re_pos hs'))).div_const (a : ℂ)
  have scale (z : ℂ) (n : ℕ) : 1 / (z / a + n) / a = (z - -(a * n : ℂ))⁻¹ := by
    rw [div_div, add_mul, div_mul_cancel₀ z (Nat.cast_ne_zero.mpr ha.ne'),
      mul_comm (n : ℂ), sub_neg_eq_add, one_div]
  calc
    _ = -((digamma ((3 / 2) / a) + Real.eulerMascheroniConstant -
      (digamma (s / a) + Real.eulerMascheroniConstant)) / a) := by ring
    _ = _ := by
      rw [← h.tsum_eq, Family.eval]
      congr 1
      refine tsum_congr fun n => ?_
      rw [sub_sub_sub_cancel_left, sub_div, scale, scale]
      simp only [gammaFam, Nat.cast_one, one_mul, partialFraction]

lemma gammaReal_diff {s : ℂ} (hs : s.re = 2) :
    logDeriv Complex.Gammaℝ s - logDeriv Complex.Gammaℝ (3 / 2) = -(gammaFam 2).eval s := by
  have h : 0 < s.re := by rw [hs]; norm_num
  rw [logDeriv_Gammaℝ (not_real_pole h), logDeriv_Gammaℝ (not_real_pole (by norm_num)),
    sub_sub_sub_cancel_right]
  simpa using scaled_digamma_diff h (a := 2) (by norm_num)

lemma gammaComplex_diff {s : ℂ} (hs : s.re = 2) :
    logDeriv Complex.Gammaℂ s - logDeriv Complex.Gammaℂ (3 / 2) = -(gammaFam 1).eval s := by
  have h : 0 < s.re := by rw [hs]; norm_num
  rw [logDeriv_Gammaℂ (ne_neg_natCast_of_re_pos h),
    logDeriv_Gammaℂ (ne_neg_natCast_of_re_pos (by norm_num)), sub_sub_sub_cancel_right]
  simpa using scaled_digamma_diff h (a := 1) (by norm_num)

private lemma euler_add_log_pi : 8 / 5 < Real.eulerMascheroniConstant + Real.log Real.pi := by
  have h := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant 7
  rw [Real.eulerMascheroniSeq, show ((7 : ℕ) : ℝ) + 1 = 2 ^ 3 by norm_num, Real.log_pow] at h
  norm_num at h
  linarith [Real.log_two_lt_d9, Real.log_three_gt_d9, Real.log_lt_log (by norm_num) Real.pi_gt_three]

lemma gammaReal_bound : (logDeriv Complex.Gammaℝ (3 / 2)).re ≤ -(4 / 5) := by
  -- Each Gauss summand at 3/4 is at most its value (zero) at 1.
  have h : HasSum (fun n : ℕ => 1 / ((n : ℝ) + 1) - 1 / (3 / 4 + (n : ℝ)))
      (Real.digamma (3 / 4) + Real.eulerMascheroniConstant) := by
    rw [← Complex.hasSum_ofReal, ofReal_add, ← digamma_ofReal]
    push_cast
    exact hasSum_gaussSeries (ne_neg_natCast_of_re_pos (by norm_num))
  have hψ : Real.digamma (3 / 4) + Real.eulerMascheroniConstant ≤ 0 := by
    refine hasSum_le (fun n => ?_) h hasSum_zero
    exact sub_nonpos.mpr (one_div_le_one_div_of_le (by positivity) (by linarith))
  rw [logDeriv_Gammaℝ (not_real_pole (by norm_num)),
    show (3 / 2 : ℂ) / 2 = ((3 / 4 : ℝ) : ℂ) by norm_num, digamma_ofReal,
    sub_re, div_ofNat_re, div_ofNat_re, ofReal_re, ofReal_re]
  linarith [euler_add_log_pi]

lemma gammaComplex_bound : (logDeriv Complex.Gammaℂ (3 / 2)).re ≤ -(8 / 5) := by
  rw [logDeriv_Gammaℂ (ne_neg_natCast_of_re_pos (by norm_num)),
    show (3 / 2 : ℂ) = 1 / 2 + 1 by norm_num, digamma_apply_add_one _
      (ne_neg_natCast_of_re_pos (by norm_num)), digamma_one_half,
    Real.log_mul (by norm_num) Real.pi_ne_zero]
  norm_num [Complex.log_re]
  linarith [euler_add_log_pi, Real.log_two_gt_d9]

end TorsionFields.PrimeEstimate
