import Universal.Prime.Basic

noncomputable section
namespace TorsionFields.PrimeEstimate

variable {B : ℝ} {a : ℕ}

private lemma window_ofReal (B x : ℝ) :
    window B x = (((Real.exp ((x + 1/2) * Real.log B) - 1)^2 / (B * (x + 1/2)^2) : ℝ) : ℂ) := by
  simp [window, Complex.ofReal_exp]

private lemma exp_half_log (hB : 0 < B) :
    Real.exp (1/2 * Real.log B) = Real.sqrt B := by
  rw [show 1/2 * Real.log B = Real.log B / 2 by ring, Real.exp_half, Real.exp_log hB]

theorem window_zero_add_one (hB : 31 ≤ B) :
    window B 0 + window B 1 = (headTerm B : ℂ) := by
  have hpos : 0 < B := by linarith
  have h : Real.exp ((1 + 1/2) * Real.log B) = B * Real.sqrt B := by
    rw [add_mul, one_mul, Real.exp_add, Real.exp_log hpos, exp_half_log hpos]
  rw [← Complex.ofReal_zero, ← Complex.ofReal_one, window_ofReal, window_ofReal,
    zero_add, exp_half_log hpos, h, show (1 + 1/2 : ℝ) = 3/2 by norm_num,
    ← Complex.ofReal_add, add_comm, headTerm]

theorem Family.norm_samples_le {ι : Type} (Z : Family ι) (hB : 31 ≤ B)
    (hcrit : ∀ i, (Z.loc i).re = 1/2) (hs : Summable Z.normTerm) :
    ‖Z.samples B‖ ≤ (B+1)^2 / B * ∑' i, Z.normTerm i := by
  have hpos : 0 < B := by linarith
  refine tsum_of_norm_bounded (hs.hasSum.mul_left ((B+1)^2 / B)) fun i => ?_
  have he : ‖Complex.exp ((Z.loc i + 1/2) * (Real.log B : ℂ)) - 1‖ ≤ B+1 := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_exp, norm_one, Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.ofReal_re, Complex.add_re, hcrit, Complex.div_ofNat_re, Complex.one_re,
      show (1/2 + 1/2 : ℝ) = 1 by norm_num, one_mul, Real.exp_log hpos]
  rw [norm_mul, Complex.norm_natCast, window, norm_div, norm_pow, norm_mul,
    Complex.norm_of_nonneg hpos.le, norm_pow]
  calc
    _ ≤ (Z.mult i : ℝ) * ((B+1)^2 / (B * ‖Z.loc i + 1/2‖^2)) := by gcongr
    _ = _ := by unfold Family.normTerm; ring

/- The tail majorant telescopes: its whole mass, starting at j = 1, is one. -/
private lemma hasSum_reciprocal_pair :
    HasSum (fun n : ℕ => 1 / (((n : ℝ) + 1) * (n + 1 + 1))) 1 := by
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun _ => by positivity) _).2 ?_
  have step (i : ℕ) : 1 / (((i : ℝ) + 1) * (i + 1 + 1)) =
      1 / ((i : ℝ) + 1) - 1 / (((i + 1 : ℕ) : ℝ) + 1) := by
    push_cast
    field_simp
    ring
  simp_rw [step, Finset.sum_range_sub' (fun i : ℕ => 1 / ((i : ℝ) + 1))]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

private lemma gamma_loc (a j : ℕ) :
    (gammaFam a).loc j = ((-((a : ℝ) * j) : ℝ) : ℂ) := by simp [gammaFam]

private lemma gamma_shift_le {j : ℕ} (ha : 1 ≤ a) (hj : 1 ≤ j) :
    -((a : ℝ) * j) + 1/2 ≤ -(j : ℝ)/2 := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  linarith [le_mul_of_one_le_left (Nat.cast_nonneg (α := ℝ) j) ha']

private lemma gamma_normTerm (a j : ℕ) :
    (gammaFam a).normTerm j = 1 / (-((a : ℝ) * j) + 1/2)^2 := by
  have he : (gammaFam a).loc j + 1/2 = ((-((a : ℝ) * j) + 1/2 : ℝ) : ℂ) := by
    simp [gammaFam]
  rw [Family.normTerm, he, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp [gammaFam]

private lemma gamma_normTerm_le {j : ℕ} (ha : 1 ≤ a) (hj : 1 ≤ j) :
    (gammaFam a).normTerm j ≤ 8 * (1 / ((j : ℝ) * (j + 1))) := by
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hx := gamma_shift_le ha hj
  have hs := pow_le_pow_left₀ (by positivity : 0 ≤ (j : ℝ)/2)
    (show (j : ℝ)/2 ≤ -(-((a : ℝ) * j) + 1/2) by linarith) 2
  rw [neg_sq] at hs
  rw [gamma_normTerm, ← mul_div_assoc, mul_one,
    div_le_div_iff₀ (sq_pos_of_neg (by linarith)) (by positivity)]
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (sub_nonneg.mpr hj')]

theorem gammaFam_regular (ha : 1 ≤ a) : (gammaFam a).Regular := by
  refine ⟨fun j => ?_, (summable_nat_add_iff 1).1 ?_⟩
  · rw [gamma_loc, Complex.ofReal_re]
    refine ⟨by linarith [show 0 ≤ (a : ℝ) * j by positivity], fun he => ?_⟩
    have h := congrArg Complex.re he
    rw [Complex.ofReal_re, Complex.div_ofNat_re, Complex.neg_re, Complex.one_re] at h
    rcases Nat.eq_zero_or_pos j with hj | hj
    · norm_num [hj] at h
    · linarith [gamma_shift_le ha hj, show (1 : ℝ) ≤ j by exact_mod_cast hj]
  · refine Summable.of_nonneg_of_le (fun n => by rw [gamma_normTerm]; positivity)
      (fun n => ?_) (hasSum_reciprocal_pair.summable.mul_left 8)
    simpa only [Nat.cast_succ] using gamma_normTerm_le ha (Nat.succ_pos n)

private lemma gamma_window_tail_le {j : ℕ} (ha : 1 ≤ a) (hB : 31 ≤ B) (hj : 1 ≤ j) :
    ‖window B ((gammaFam a).loc j)‖ ≤ 1 / ((j : ℝ) * (j + 1)) := by
  have hpos : 0 < B := by linarith
  have hx : -((a : ℝ) * j) + 1/2 ≤ 0 := by
    linarith [gamma_shift_le ha hj, Nat.cast_nonneg (α := ℝ) j]
  have he := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg hx (Real.log_nonneg (show 1 ≤ B by linarith)))
  have hs : (Real.exp ((-((a : ℝ) * j) + 1/2) * Real.log B) - 1)^2 ≤ 1 := by
    nlinarith [Real.exp_pos ((-((a : ℝ) * j) + 1/2) * Real.log B)]
  rw [gamma_loc, window_ofReal, Complex.norm_of_nonneg (by positivity)]
  calc
    _ ≤ 1 / (B * (-((a : ℝ) * j) + 1/2)^2) := by gcongr
    _ = (gammaFam a).normTerm j / B := by rw [gamma_normTerm, div_div, mul_comm B]
    _ ≤ 8 * (1 / ((j : ℝ) * (j + 1))) / B := by gcongr; exact gamma_normTerm_le ha hj
    _ ≤ _ := by rw [div_le_iff₀ hpos, mul_comm]; gcongr; linarith

theorem norm_gammaFam_samples_le (ha : 1 ≤ a) (hB : 31 ≤ B) :
    ‖(gammaFam a).samples B‖ ≤ 5 := by
  have hpos : 0 < B := by linarith
  have hzero : ‖window B ((gammaFam a).loc 0)‖ ≤ 4 := by
    rw [gamma_loc, Nat.cast_zero, mul_zero, neg_zero, window_ofReal,
      Complex.norm_of_nonneg (by positivity), zero_add, exp_half_log hpos,
      div_le_iff₀ (by positivity)]
    nlinarith [Real.sq_sqrt hpos.le, Real.one_le_sqrt.mpr (show 1 ≤ B by linarith)]
  have htail (n : ℕ) : ‖window B ((gammaFam a).loc (n+1))‖ ≤
      1 / (((n : ℝ) + 1) * (n + 1 + 1)) := by
    simpa only [Nat.cast_succ] using gamma_window_tail_le ha hB (Nat.succ_pos n)
  have hs : Summable (fun n : ℕ => window B ((gammaFam a).loc (n+1))) :=
    Summable.of_norm_bounded hasSum_reciprocal_pair.summable htail
  have hm (j : ℕ) : (gammaFam a).mult j = 1 := rfl
  simp only [Family.samples, hm, Nat.cast_one, one_mul]
  rw [tsum_eq_zero_add' (f := fun j => window B ((gammaFam a).loc j)) hs,
    show (5 : ℝ) = 4 + 1 by norm_num]
  refine (norm_add_le _ _).trans (add_le_add hzero ?_)
  exact tsum_of_norm_bounded hasSum_reciprocal_pair htail

end TorsionFields.PrimeEstimate
