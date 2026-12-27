import Universal.Prime.LaplaceAtom
import Universal.Prime.LaplaceSpectra
import Universal.Prime.LaplaceUnique
import Universal.Prime.LaplacePrime
import Universal.Prime.WindowBounds

/-! Fourier uniqueness on the vertical line Re s = 2 gives the inverse
transform. Three evaluations cancel the constants and all terms supported
at the auxiliary pole −1/2. -/
noncomputable section
namespace TorsionFields.PrimeEstimate
open NumberField NumberField.InfinitePlace Module Set

variable {K : Type} [Field K] [NumberField K] {ι : Type} (Z : ZetaData K ι)

lemma ZetaData.regular : Z.zeros.Regular := by
  refine ⟨fun i => ⟨(Z.critical i).le,fun h => ?_⟩, Z.summable⟩
  have he := Z.critical i
  rw [h] at he
  norm_num at he

private def expression (t : ℝ) :=
  Z.const * base t + atom 0 t + atom 1 t - Z.zeros.inverse t -
    nrRealPlaces K * (gammaFam 2).inverse t - nrComplexPlaces K * (gammaFam 1).inverse t

private lemma expression_eq : EqOn (rampSum K) (expression Z) (Ici 0) := by
  have hbase : Continuous base := by unfold base; fun_prop
  have hatom (z : ℂ) : Continuous (atom z) := by unfold atom; fun_prop
  have h2 := gammaFam_regular (a := 2) (by decide)
  have h1 := gammaFam_regular (a := 1) le_rfl
  have he : ContinuousOn (expression Z) (Ici 0) :=
    (((((continuousOn_const.mul hbase.continuousOn).add (hatom 0).continuousOn).add
      (hatom 1).continuousOn).sub (Z.zeros.continuousOn_inverse Z.regular)).sub
      (continuousOn_const.mul ((gammaFam 2).continuousOn_inverse h2))).sub
      (continuousOn_const.mul ((gammaFam 1).continuousOn_inverse h1))
  have he0 : expression Z 0 = 0 := by simp [expression,Family.inverse_zero,base,atom]
  refine Transforms.unique (continuousOn_rampSum K) he (rampSum_zero K) he0 ?_
  intro s hs
  have ha := fun z => transforms_atom (z := z) hs
  refine ⟨_,transforms_rampSum hs (Z.identity s hs) (fun _ => transforms_base),?_⟩
  have hp := ((((((transforms_base hs).const_mul Z.const).add
    (ha 0 (by norm_num) (by norm_num))).add (ha 1 (by norm_num) (by norm_num))).sub
    (Z.zeros.transforms_inverse Z.regular hs ha)).sub
    (((gammaFam 2).transforms_inverse h2 hs ha).const_mul (nrRealPlaces K))).sub
    (((gammaFam 1).transforms_inverse h1 hs ha).const_mul (nrComplexPlaces K))
  simpa only [add_div,sub_div,← mul_div_assoc,mul_one] using! hp

lemma sample_add (B : ℝ) (f g : ℝ → ℂ) :
    sample B (fun t => f t + g t) = sample B f + sample B g := by unfold sample; ring
lemma sample_sub (B : ℝ) (f g : ℝ → ℂ) :
    sample B (fun t => f t - g t) = sample B f - sample B g := by unfold sample; ring
lemma sample_mul (B : ℝ) (c : ℂ) (f : ℝ → ℂ) :
    sample B (fun t => c * f t) = c * sample B f := by unfold sample; ring

theorem ZetaData.formula {B : ℝ} (hB : 31 ≤ B) :
    (primeSum K B:ℂ) = (headTerm B : ℂ) - Z.zeros.samples B -
      (nrRealPlaces K:ℂ) * (gammaFam 2).samples B - (nrComplexPlaces K:ℂ) * (gammaFam 1).samples B := by
  have hb : 1 ≤ B := by linarith
  have ht := Real.log_nonneg hb
  have hpos := zero_lt_one.trans_le hb
  have h : sample B (rampSum K) = sample B (expression Z) := by
    rw [sample,sample,expression_eq Z (mem_Ici.mpr ht),expression_eq Z (mem_Ici.mpr (le_refl 0)),
      expression_eq Z (mem_Ici.mpr (show 0 ≤ 2*Real.log B by positivity))]
  rw [← sample_rampSum K hb,h]
  unfold expression
  rw [sample_sub,sample_sub,sample_sub,sample_add,sample_add,sample_mul,sample_base hpos,
    mul_zero,zero_add,sample_atom hpos,sample_atom hpos,window_zero_add_one hB,
    Z.zeros.sample_inverse Z.regular hb (sample_atom hpos),sample_mul,sample_mul,
    Family.sample_inverse _ (gammaFam_regular (a := 2) (by decide)) hb (sample_atom hpos),
    Family.sample_inverse _ (gammaFam_regular (a := 1) le_rfl) hb (sample_atom hpos)]

include Z in
theorem ZetaData.estimate : Estimate K := by
  intro B hB
  have hb : 0 < B := by linarith
  have hz := (Z.zeros.norm_samples_le hB Z.critical Z.summable).trans
    (mul_le_mul_of_nonneg_left Z.bound (by positivity))
  have hr := mul_le_mul_of_nonneg_left (norm_gammaFam_samples_le (a := 2) (by decide) hB)
    (Nat.cast_nonneg (nrRealPlaces K))
  have hc := mul_le_mul_of_nonneg_left (norm_gammaFam_samples_le (a := 1) le_rfl hB)
    (Nat.cast_nonneg (nrComplexPlaces K))
  have hd : (nrRealPlaces K:ℝ) + 2 * nrComplexPlaces K = finrank ℚ K := by
    exact_mod_cast card_add_two_mul_card_eq_rank K
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,Z.formula hB]
  set u := (nrRealPlaces K:ℂ) * (gammaFam 2).samples B
  set v := (nrComplexPlaces K:ℂ) * (gammaFam 1).samples B
  rw [show (headTerm B:ℂ) - Z.zeros.samples B - u - v - ↑(headTerm B) =
    -(Z.zeros.samples B + u + v) by ring,norm_neg]
  refine (norm_add_le ..).trans ((add_le_add_left (norm_add_le ..) _).trans ?_)
  unfold u v
  rw [norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_natCast]
  unfold errorBudget
  linarith [Nat.cast_nonneg (α := ℝ) (nrComplexPlaces K)]

end TorsionFields.PrimeEstimate
