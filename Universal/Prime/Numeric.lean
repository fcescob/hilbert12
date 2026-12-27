import Universal.Prime.Basic

/-! Numerical part of the compact window argument. Here D = log |disc K|,
A is an upper bound for log N b, and r is the degree of a nontrivial subfield. -/
noncomputable section
namespace TorsionFields.PrimeEstimate
open Real

variable {B d D A r E H Y : ℝ}

lemma head_lower (hB : 31 ≤ B) : (4/9*B-0.18)*B ≤ headTerm B := by
  have hb : 0 < B := by linarith
  have ht := Real.sq_sqrt hb.le
  have hs : Real.sqrt B ≤ B/5 := by nlinarith [Real.sqrt_nonneg B]
  refine le_trans ?_ (le_add_of_nonneg_right (by positivity) :
    (B * Real.sqrt B - 1)^2 / (B * (3/2)^2) ≤ headTerm B)
  rw [le_div_iff₀ (by positivity)]
  nlinarith only [congrArg (fun x : ℝ => B^2 * x) ht,
    mul_le_mul_of_nonneg_left hs hb.le,sq_nonneg B]

lemma log_tangent {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    Real.log x ≤ Real.log t + x/t - 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx ht)
  rw [Real.log_div hx.ne' ht.ne'] at h
  linarith

lemma psi_bound (hB : 57 ≤ B) : Chebyshev.psi B ≤ 2.5*B := by
  have hpos : 0 < B := by linarith
  have ht := Real.sq_sqrt hpos.le
  have hs : 7.5 ≤ Real.sqrt B := by nlinarith [Real.sqrt_nonneg B]
  have he := log_tangent (Real.sqrt_pos.mpr hpos) (show (0:ℝ) < 2^3 by norm_num)
  rw [Real.log_sqrt hpos.le,Real.log_pow] at he
  norm_num only [Nat.cast_ofNat] at he
  have hlog : 2 * Real.log B ≤ 1.1 * Real.sqrt B := by linarith [Real.log_two_lt_d9]
  have h4 : Real.log 4 ≤ 1.4 := by
    rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
    norm_num only [Nat.cast_ofNat]; linarith [Real.log_two_lt_d9]
  refine (Chebyshev.psi_le (by linarith : 1 ≤ B)).trans ?_
  nlinarith only [ht,mul_le_mul_of_nonneg_left hlog (Real.sqrt_nonneg B),
    mul_le_mul_of_nonneg_right h4 hpos.le]

private lemma scaled_factor {c : ℝ} (hb : 0 < B) (hc : (B+1)^2 ≤ c*B^2) :
    (B+1)^2/B ≤ c*B := by
  rw [div_le_iff₀ hb, mul_assoc,← sq]
  exact hc

/-- The polar mass strictly exceeds the largest possible error in the absence
of a nonsplitting degree-one prime in the window. -/
private lemma numerical (hd : d=1 ∨ 2 ≤ d) (hD : 0 ≤ D) (hA : 4.8*d ≤ A)
    (he : B = 5*(D+A)+2*d+5) (hh : H ≤ 3/4 * d * Chebyshev.psi B) (h1 : d=1 → H=0)
    (hex : E ≤ (3/2) * Real.log B * A / 0.69) :
    (B+1)^2 / B * (2*D+A+8-16/5*d) + 20*d + 2*(H+E) < headTerm B := by
  have hB : 31 ≤ B := by rcases hd with h|h <;> linarith
  have hb : 0 < B := by linarith
  have hd' : 1 ≤ d := by rcases hd with h|h <;> linarith
  have ha : 0 ≤ A := by linarith
  have hT : 0 ≤ 2*D+A+8-16/5*d := by linarith
  apply lt_of_lt_of_le _ (head_lower hB)
  rcases hd with hd|hd
  · have hu := scaled_factor hb (c := 1.07) (by nlinarith [sq_nonneg (B-31)])
    have hl := log_tangent hb (show (0:ℝ) < 2^5 by norm_num)
    rw [Real.log_pow] at hl
    norm_num only [Nat.cast_ofNat] at hl
    have hl' : 3 * Real.log B ≤ 0.49 * B * 0.69 := by linarith [Real.log_two_lt_d9]
    have he' : 2 * E ≤ 0.49 * A * B := by
      rw [le_div_iff₀ (by norm_num)] at hex
      exact (mul_le_mul_iff_left₀ (by norm_num : (0:ℝ) < 0.69)).mp
        (by linarith only [hex,mul_le_mul_of_nonneg_right hl' ha])
    have he'' : 1.07 * (2*D+A+8-16/5*d) + 0.65 + 0.49*A < 4/9*B-0.18 := by linarith
    rw [h1 hd]
    nlinarith only [mul_le_mul_of_nonneg_right hu hT,he',mul_lt_mul_of_pos_right he'' hb,hd,hB]
  · have hB' : 57 ≤ B := by linarith
    have hu := scaled_factor hb (c := 1.04) (by nlinarith [sq_nonneg (B-57)])
    have hl := log_tangent hb (show (0:ℝ) < 2^6 by norm_num)
    rw [Real.log_pow] at hl
    norm_num only [Nat.cast_ofNat] at hl
    have hl' : 3 * Real.log B ≤ 0.32 * B * 0.69 := by linarith [Real.log_two_lt_d9]
    have he' : 2 * E ≤ 0.32 * A * B := by
      rw [le_div_iff₀ (by norm_num)] at hex
      exact (mul_le_mul_iff_left₀ (by norm_num : (0:ℝ) < 0.69)).mp
        (by linarith only [hex,mul_le_mul_of_nonneg_right hl' ha])
    have hh' : 2 * H ≤ 3.75*d*B := by
      nlinarith only [hh,mul_le_mul_of_nonneg_left (psi_bound hB') (by linarith : 0 ≤ d)]
    have he'' : 1.04 * (2*D+A+8-16/5*d) + 0.36*d + 3.75*d + 0.32*A < 4/9*B-0.18 := by linarith
    nlinarith only [mul_le_mul_of_nonneg_right hu hT,he',hh',mul_lt_mul_of_pos_right he'' hb,
      mul_le_mul_of_nonneg_right hB' (by linarith : 0 ≤ d),hd]

theorem prime_contradiction (hd : d=1 ∨ 2 ≤ d) (hD : 0 ≤ D) (hA : 4.8*d ≤ A)
    (he : B = 5*(D+A)+2*d+5) (hr : 2 ≤ r) (hy : Y ≤ r*(D+A))
    (hh : H ≤ 3/4 * d * Chebyshev.psi B) (h1 : d=1 → H=0)
    (hex : E ≤ (3/2) * Real.log B * A / 0.69) (hen : 0 ≤ H+E)
    {u v : ℝ} (hu : |u-headTerm B| ≤ errorBudget B D d)
    (hv : |v-headTerm B| ≤ errorBudget B Y (r*d)) (hs : r*u ≤ v+r*(H+E)) : False := by
  have hd' : 1 ≤ d := by rcases hd with h|h <;> linarith
  have hb : 0 < B := by linarith
  have hZ : r * zeroBudget D d + zeroBudget Y (r*d) ≤ (r-1)*(2*D+A+8-16/5*d) := by
    unfold zeroBudget
    nlinarith only [hy,mul_nonneg (by linarith : 0 ≤ r-2) (by linarith : 0 ≤ D+A/2+16/3-8/5*d)]
  have he' : r*errorBudget B D d + errorBudget B Y (r*d) + r*(H+E) ≤
      (r-1)*((B+1)^2 / B * (2*D+A+8-16/5*d) + 20*d + 2*(H+E)) := by
    unfold errorBudget
    linarith only [mul_le_mul_of_nonneg_left hZ (by positivity : 0 ≤ (B+1)^2/B),
      mul_nonneg (by linarith : 0 ≤ r-2) (by linarith : 0 ≤ d),
      mul_nonneg (by linarith : 0 ≤ r-2) hen]
  have hlt := mul_lt_mul_of_pos_left (numerical hd hD hA he hh h1 hex) (by linarith : 0 < r-1)
  linarith only [he',hlt,hs,(abs_le.mp hv).2,
    mul_le_mul_of_nonneg_left (abs_le.mp hu).1 (by linarith : 0 ≤ r)]

end TorsionFields.PrimeEstimate
