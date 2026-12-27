import Universal.Prime.Masses
import OAI.NumberTheory.ExtendedRiemannHypothesis.Main
import Universal.Prime.PrimeSeriesFactors

noncomputable section
namespace TorsionFields.PrimeEstimate
open NumberField

variable {K : Type} [Field K] [NumberField K] {s : ℂ}

private lemma hasSum_powers (hs : 1 < s.re) (v : Place K) :
    HasSum (fun j : ℕ => primeSeries K s (v,j)) (logDeriv (eulerDenom v) s) := by
  let a := Real.log v.asIdeal.absNorm
  let x := Complex.exp (-s * (a : ℂ))
  have ha : 0 < a := Real.log_pos (by exact_mod_cast norm_gt v)
  have hx : ‖x‖ < 1 := by
    unfold x
    rw [Complex.norm_exp, Real.exp_lt_one_iff]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.neg_re]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (zero_lt_one.trans hs)) ha
  have hd : HasDerivAt (eulerDenom v) (x * a) s := by
    unfold eulerDenom
    simpa [x, a] using ((((hasDerivAt_id' s).neg.mul_const (a : ℂ)).cexp).const_sub 1)
  rw [logDeriv_apply, hd.deriv, div_eq_mul_inv, show eulerDenom v s = 1 - x from rfl]
  refine ((hasSum_geometric_of_norm_lt_one hx).mul_left _).congr_fun fun j => ?_
  have hp : Complex.exp (-s * (Real.log (size (v,j)) : ℂ)) = x ^ (j+1) := by
    unfold x a
    rw [size, Nat.cast_pow, Real.log_pow, Complex.ofReal_mul, Complex.ofReal_natCast,
      ← Complex.exp_nat_mul]
    congr 1
    ring
  rw [primeSeries, hp, pow_succ, mass]
  unfold a
  ring

private lemma primeSeries_re (s : ℂ) (i : Index K) :
    (primeSeries K s.re i).re = ‖primeSeries K s i‖ := by
  have hm : 0 ≤ mass i := Real.log_nonneg (by exact_mod_cast (norm_gt i.1).le)
  rw [primeSeries, primeSeries, norm_mul, Complex.norm_real, Real.norm_of_nonneg hm,
    Complex.norm_exp, ← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.neg_re]

/-- The absolutely convergent prime-power expansion of the negative logarithmic derivative. -/
theorem hasSum_primeSeries (K : Type) [Field K] [NumberField K] (hs : 1 < s.re) :
    HasSum (primeSeries K s) (-logDeriv (dedekindZeta K) s) := by
  have hr : 1 < (s.re : ℂ).re := hs
  have hn (v : Place K) : HasSum (fun j : ℕ => ‖primeSeries K s (v,j)‖)
      (logDeriv (eulerDenom v) s.re).re :=
    (Complex.hasSum_re (hasSum_powers hr v)).congr_fun fun _ => (primeSeries_re s _).symm
  have ha : Summable (primeSeries K s) := by
    refine Summable.of_norm ((summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
      ⟨fun v => (hn v).summable, ?_⟩)
    exact (Complex.hasSum_re (hasSum_factors K hr)).summable.congr fun v => (hn v).tsum_eq.symm
  have he := (ha.hasSum.prod_fiberwise (hasSum_powers hs)).unique (hasSum_factors K hs)
  exact he ▸ ha.hasSum

theorem logDeriv_dedekindZeta_nonpos (K : Type) [Field K] [NumberField K] :
    (logDeriv (dedekindZeta K) (3/2 : ℂ)).re ≤ 0 := by
  have h := Complex.hasSum_re (hasSum_primeSeries K (s := ((3/2 : ℝ) : ℂ)) (by norm_num))
  have hn := h.nonneg fun i => (norm_nonneg _).trans_eq (primeSeries_re ((3/2 : ℝ) : ℂ) i).symm
  simpa using hn

end TorsionFields.PrimeEstimate
