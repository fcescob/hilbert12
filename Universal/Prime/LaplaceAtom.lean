import Universal.Prime.Basic

noncomputable section
namespace TorsionFields.PrimeEstimate
open MeasureTheory Set Filter
open scoped Topology

variable {s z : ℂ} {B : ℝ}

private lemma halfline_exp {a : ℂ} (ha : 0 < a.re) :
    IntegrableOn (fun t : ℝ => Complex.exp (-a * t)) (Ioi 0) ∧
    (∫ t : ℝ in Ioi 0, Complex.exp (-a * t)) = 1 / a := by
  have hn : (-a).re < 0 := by simpa using ha
  exact ⟨integrableOn_exp_mul_complex_Ioi hn 0, by simpa using integral_exp_mul_complex_Ioi hn 0⟩

private lemma halfline_exp_mul {a : ℂ} (ha : 0 < a.re) :
    IntegrableOn (fun t : ℝ => Complex.exp (-a * t) * t) (Ioi 0) ∧
    (∫ t : ℝ in Ioi 0, Complex.exp (-a * t) * t) = 1 / a ^ 2 := by
  let f (t : ℝ) := Complex.exp (-a * t)
  have hn (t : ℝ) (ht : 0 < t) : ‖f t * t‖ = t ^ (1 : ℝ) * Real.exp (-a.re * t) := by
    simp [f, Complex.norm_exp, ht.le, mul_comm]
  have hi : IntegrableOn (fun t : ℝ => f t * t) (Ioi 0) := by
    refine (integrable_norm_iff (Continuous.aestronglyMeasurable (by unfold f; fun_prop))).mp ?_
    refine (integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num : (-1 : ℝ) < 1)
      zero_lt_one ha).congr_fun (fun t ht => ?_) measurableSet_Ioi
    simp only [hn t ht, Real.rpow_one]
  refine ⟨hi, ?_⟩
  have hlim : Tendsto (fun t : ℝ => f t * t) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 _ ha).congr'
      ((eventually_gt_atTop 0).mono fun t ht => (hn t ht).symm)
  have hd : ∀ t ∈ Ici (0 : ℝ), HasDerivAt (fun x : ℝ => -(f x * x)) (f t * t * a - f t) t := by
    intro t _
    have ht : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t := by
      simpa using! Complex.ofRealCLM.hasDerivAt (x := t)
    convert! (((ht.const_mul (-a)).cexp.mul ht).neg) using 1
    unfold f
    ring
  obtain ⟨he, heq⟩ := halfline_exp ha
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hd ((hi.mul_const a).sub he)
    (show Tendsto (fun t : ℝ => -(f t * t)) atTop (𝓝 0) by simpa using hlim.neg)
  rw [integral_sub (hi.mul_const a) he, integral_mul_const, heq] at h
  rw [sq, ← div_div, eq_div_iff (Complex.ne_zero_of_re_pos ha)]
  exact sub_eq_zero.mp (by simpa only [Complex.ofReal_zero, mul_zero, neg_zero, sub_zero] using h)

lemma transforms_base (hs : s.re = 2) : Transforms base s (1 / (s + 1/2)^2) := by
  have h : (fun t : ℝ => Complex.exp (-s * t) * base t) =
      fun t : ℝ => Complex.exp (-(s + 1/2) * t) * t := by
    funext t
    rw [base, ← mul_assoc, ← Complex.exp_add, show -s * t + -(t : ℂ)/2 = -(s + 1/2) * t by ring]
  rw [Transforms, h]
  exact halfline_exp_mul (by norm_num [hs])

lemma transforms_atom (hs : s.re = 2) (hz : z.re ≤ 1) (hz' : z ≠ -1/2) :
    Transforms (atom z) s (partialFraction z s / (s + 1/2)^2) := by
  have hsz : 0 < (s-z).re := by rw [Complex.sub_re, hs]; linarith
  have hs' : 0 < (s+1/2).re := by norm_num [hs]
  obtain ⟨hi, hei⟩ := halfline_exp hsz
  obtain ⟨hj, hej⟩ := halfline_exp hs'
  obtain ⟨hb, heb⟩ := transforms_base hs
  have h : (fun t : ℝ => Complex.exp (-s * t) * atom z t) = fun t : ℝ =>
      (Complex.exp (-(s-z) * t) - Complex.exp (-(s+1/2) * t)) / (z+1/2)^2 -
      (Complex.exp (-s * t) * base t) * (2 / ((z+1/2)*(3/2-z))) := by
    funext t
    rw [atom, mul_sub, ← mul_div_assoc, mul_sub, ← Complex.exp_add, ← Complex.exp_add,
      show -s * t + z * t = -(s-z) * t by ring,
      show -s * t + -(t : ℂ)/2 = -(s+1/2) * t by ring, mul_assoc _ (base t)]
  rw [Transforms, h]
  refine ⟨((hi.sub' hj).div_const _).sub (hb.mul_const _), ?_⟩
  rw [integral_sub ((hi.sub' hj).div_const _) (hb.mul_const _), integral_div, integral_sub hi hj,
    integral_mul_const, hei, hej, heb, partialFraction]
  have hz0 : z+1/2 ≠ 0 := fun h => hz' (by rw [neg_div]; exact eq_neg_of_add_eq_zero_left h)
  have hz1 : 3/2-z ≠ 0 := Complex.ne_zero_of_re_pos (by norm_num; linarith)
  have hsum : s-z + (z+1/2) = s+1/2 := by ring
  have htwo : z+1/2 + (3/2-z) = 2 := by ring
  generalize s+1/2 = a at hsum hs' ⊢
  generalize z+1/2 = b at hsum htwo hz0 ⊢
  generalize 3/2-z = c at htwo hz1 ⊢
  field_simp [Complex.ne_zero_of_re_pos hsz, Complex.ne_zero_of_re_pos hs']
  rw [← hsum, ← htwo]
  ring

private lemma exp_half_log (hB : 0 < B) :
    Complex.exp ((Real.log B : ℂ) / 2) = Real.sqrt B := by
  have h := Real.exp_log (Real.sqrt_pos.mpr hB)
  rw [Real.log_sqrt hB.le] at h
  simpa only [Complex.ofReal_exp, Complex.ofReal_div, Complex.ofReal_ofNat] using
    congrArg Complex.ofReal h

lemma sample_base (hB : 0 < B) : sample B base = 0 := by
  simp only [sample, base, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_zero,
    mul_zero, zero_div, add_zero, neg_div, Complex.exp_neg]
  rw [show 2 * (Real.log B : ℂ) / 2 = (Real.log B : ℂ) / 2 + (Real.log B : ℂ) / 2 by ring,
    Complex.exp_add, exp_half_log hB, mul_inv]
  ring

private lemma sample_exp (hB : 0 < B) (z : ℂ) :
    sample B (fun t => Complex.exp (z*t)) =
      (Complex.exp ((z+1/2)*(Real.log B : ℂ)) - 1)^2 / B := by
  have hsqrt : (Real.sqrt B : ℂ)^2 = B := by exact_mod_cast Real.sq_sqrt hB.le
  have hne : (Real.sqrt B : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hB).ne'
  simp only [sample, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero]
  rw [show z * (2 * (Real.log B : ℂ)) = z * Real.log B + z * Real.log B by ring,
    Complex.exp_add, show (z + 1/2) * (Real.log B : ℂ) = z * Real.log B + (Real.log B : ℂ) / 2 by ring,
    Complex.exp_add, exp_half_log hB, ← hsqrt]
  field_simp
  ring

lemma sample_atom (hB : 0 < B) (z : ℂ) : sample B (atom z) = window B z := by
  calc
    _ = (sample B (fun t => Complex.exp (z*t)) - sample B (fun t => Complex.exp (-1/2*t))) /
        (z+1/2)^2 - sample B base * (2 / ((z+1/2)*(3/2-z))) := by
      simp only [sample, atom, show ∀ t : ℝ, (-1/2 : ℂ)*t = -(t : ℂ)/2 by intro t; ring]
      ring
    _ = _ := by
      rw [sample_base hB, sample_exp hB, sample_exp hB, show (-1/2 : ℂ) + 1/2 = 0 by ring,
        zero_mul, Complex.exp_zero, sub_self, zero_pow (by decide : 2 ≠ 0), zero_div, sub_zero,
        zero_mul, sub_zero, div_div, window]

end TorsionFields.PrimeEstimate
