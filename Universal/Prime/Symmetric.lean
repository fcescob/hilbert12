import Universal.Prime.Basic
import TauCeti.Analysis.Complex.Hadamard.OrderOne

/-! The two evaluations at 3/2 and −1/2 pair term by term. In particular
we never split a conditionally convergent sum over zeros. -/
noncomputable section
namespace TorsionFields.PrimeEstimate
open TauCeti Complex Set

abbrev Zeros (f : ℂ → ℂ) := (MeromorphicOn.divisor f univ).support

def spectrum (f : ℂ → ℂ) : Family (Zeros f) where
  loc ρ := ρ.val
  mult ρ := (MeromorphicOn.divisor f univ ρ).toNat

variable {f : ℂ → ℂ} (hf : Differentiable ℂ f) (ho : OrderLE f 1) (h0 : f 0 ≠ 0)

include hf in
lemma spectrum_critical (hc : ∀ z, f z = 0 → z.re = 1/2) (ρ : Zeros f) :
    ((spectrum f).loc ρ).re = 1/2 :=
  hc ρ ((hf.analyticAt ρ).apply_eq_zero_of_divisor_ne_zero ρ.property)

include hf ho h0 in
lemma hasSum_difference {s t : ℂ} (hs : f s ≠ 0) (ht : f t ≠ 0) :
    HasSum (fun ρ : Zeros f => ((spectrum f).mult ρ : ℂ) *
      ((s - ρ.val)⁻¹ - (t - ρ.val)⁻¹)) (logDeriv f s - logDeriv f t) := by
  have hsum (z : ℂ) := (ho.summable_norm_divisor_mul_one_div_sub_add_one_div hf
    (by norm_num) z).of_norm.hasSum
  rw [ho.logDeriv_eq_add_tsum hf h0 hs,ho.logDeriv_eq_add_tsum hf h0 ht,
    add_sub_add_left_eq_sub]
  refine ((hsum s).sub (hsum t)).congr_fun fun ρ => ?_
  simp only [spectrum, one_div, mul_sub, mul_add, add_sub_add_right_eq_sub]

include hf ho h0 in
lemma eval_spectrum {s : ℂ} (hs : f s ≠ 0) (ht : f (3/2) ≠ 0) :
    (spectrum f).eval s = logDeriv f s - logDeriv f (3/2) :=
  (hasSum_difference hf ho h0 hs ht).tsum_eq

lemma logDeriv_reflect (h : ∀ z, f (1-z) = f z) (z : ℂ) : logDeriv f (1-z) = -logDeriv f z := by
  have he := deriv_comp_const_sub f 1 z
  rw [show (fun w => f (1-w)) = f from funext h] at he
  rw [logDeriv_apply, logDeriv_apply, h, he, neg_div, neg_neg]

private lemma reflected_mass (z : ℂ) (hz : z.re = 1/2) (m : ℕ) :
    (((m:ℂ) * ((3/2-z)⁻¹ - (1-3/2-z)⁻¹)).re / 2) = (m:ℝ) / ‖z+1/2‖^2 := by
  simp only [mul_re,natCast_re,natCast_im,zero_mul,sub_zero,sub_re,inv_re,
    ← normSq_eq_norm_sq,normSq_apply,sub_im,add_re,add_im,hz]
  norm_num
  ring

include hf ho h0 in
theorem hasSum_mass (he : ∀ z, f (1-z) = f z) (hc : ∀ z, f z = 0 → z.re = 1/2)
    (ht : f (3/2) ≠ 0) :
    HasSum (spectrum f).normTerm (logDeriv f (3/2)).re := by
  have ht' : f (1-3/2) ≠ 0 := by rwa [he]
  have h := (Complex.hasSum_re (hasSum_difference hf ho h0 ht ht')).div_const (2:ℝ)
  rw [logDeriv_reflect he,sub_neg_eq_add,add_re,add_self_div_two] at h
  exact h.congr_fun fun ρ => (reflected_mass ρ.val (spectrum_critical hf hc ρ) _).symm

end TorsionFields.PrimeEstimate
