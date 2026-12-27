import Universal.Prime.Masses

noncomputable section
namespace TorsionFields.PrimeEstimate
open MeasureTheory Set Topology
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

private lemma finite_indices (x : ℝ) : {i : Index K | (size i : ℝ) ≤ x}.Finite := by
  refine ((finite_places (K := K) x).prod (finite_Iic ⌊x⌋₊)).subset fun i hi => ?_
  change (size i : ℝ) ≤ x at hi
  change (i.1.asIdeal.absNorm : ℝ) ≤ x ∧ i.2 ≤ ⌊x⌋₊
  have hj : i.2 + 1 < size i :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (norm_gt i.1) _)
  exact ⟨(Nat.cast_le.mpr (Nat.le_self_pow (Nat.succ_ne_zero i.2) _)).trans hi,
    (Nat.le_succ i.2).trans (hj.le.trans (Nat.le_floor hi))⟩

private lemma log_size_pos (i : Index K) : 0 < Real.log (size i) :=
  Real.log_pos (by exact_mod_cast size_gt i)

private lemma ramp_term_zero (i : Index K) {t : ℝ} (ht : Real.exp t < size i) :
    (mass i : ℂ) * ramp (size i) t = 0 := by
  have h := Real.log_lt_log (Real.exp_pos _) ht
  rw [Real.log_exp] at h
  rw [ramp, max_eq_right (sub_nonpos.mpr h.le), mul_zero, Complex.ofReal_zero, mul_zero]

private lemma rampSum_eq_zero_of_nonpos (K : Type) [Field K] [NumberField K]
    {t : ℝ} (ht : t ≤ 0) : rampSum K t = 0 := by
  refine (tsum_congr (g := fun _ => (0 : ℂ)) fun i => ramp_term_zero i ?_).trans tsum_zero
  exact (Real.exp_le_one_iff.mpr ht).trans_lt (by exact_mod_cast size_gt i)

lemma rampSum_zero (K : Type) [Field K] [NumberField K] : rampSum K 0 = 0 :=
  rampSum_eq_zero_of_nonpos K le_rfl

lemma continuousOn_rampSum (K : Type) [Field K] [NumberField K] :
    ContinuousOn (rampSum K) (Ici 0) := by
  intro t _
  let S := (finite_indices (K := K) (Real.exp (t+1))).toFinset
  have hc : Continuous (fun u => ∑ i ∈ S, (mass i : ℂ) * ramp (size i) u) := by
    apply continuous_finsetSum
    intro i _
    unfold ramp
    fun_prop
  apply ContinuousAt.continuousWithinAt
  refine hc.continuousAt.congr_of_eventuallyEq ?_
  filter_upwards [gt_mem_nhds (show t < t+1 by linarith)] with u hu
  refine tsum_eq_sum fun i hi => ramp_term_zero i ?_
  exact (Real.exp_lt_exp.mpr hu).trans_le (le_of_not_ge fun h => hi (by simpa [S] using h))

private lemma ramp_hasSum (K : Type) [Field K] [NumberField K] (t : ℝ) :
    HasSum (fun i : Index K => (mass i : ℂ) * ramp (size i) t) (rampSum K t) := by
  refine (summable_of_hasFiniteSupport ?_).hasSum
  exact (finite_indices (Real.exp t)).subset fun i hi => le_of_not_gt fun h => hi (ramp_term_zero i h)

lemma primeSum_eq_tsum_perPlace (K : Type) [Field K] [NumberField K] {B : ℝ} (hB : 1 ≤ B) :
    primeSum K B = ∑' v : Place K, perPlace B v := by
  have h : Summable (fun i : Index K => mass i * weight B (size i)) := by
    refine summable_of_hasFiniteSupport ((finite_indices (B^2)).subset fun i hi => ?_)
    change (size i : ℝ) ≤ B^2
    change mass i * weight B (size i) ≠ 0 at hi
    exact le_of_not_gt fun he => hi (by rw [weight_zero (by linarith : 0 < B) he, mul_zero])
  exact h.tsum_prod

private lemma ramp_difference {B : ℝ} (hB : 1 ≤ B) (i : Index K) :
    ramp (size i) (2 * Real.log B) - 2 / Real.sqrt B * ramp (size i) (Real.log B) =
      weight B (size i) := by
  have hB' : 0 < B := by linarith
  have hn : (0 : ℝ) < size i := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (size_gt i))
  have h₂ : Real.exp ((Real.log (size i) - 2 * Real.log B) / 2) = Real.sqrt (size i) / B := by
    rw [show (Real.log (size i) - 2 * Real.log B) / 2 = Real.log (size i) / 2 - Real.log B by ring,
      Real.exp_sub, ← Real.log_sqrt hn.le, Real.exp_log (by positivity), Real.exp_log hB']
  have h₁ : Real.exp ((Real.log (size i) - Real.log B) / 2) =
      Real.sqrt (size i) / Real.sqrt B := by
    rw [sub_div, Real.exp_sub, ← Real.log_sqrt hn.le, ← Real.log_sqrt hB'.le,
      Real.exp_log (by positivity), Real.exp_log (by positivity)]
  rw [ramp, ramp, weight, h₂, h₁, ← mul_assoc (2 / Real.sqrt B), div_mul_div_comm,
    Real.mul_self_sqrt hB'.le, mul_div_assoc]
  by_cases h : Real.log (size i) ≤ Real.log B
  · rw [max_eq_left (by linarith [log_size_pos i] : 0 ≤ 2 * Real.log B - Real.log (size i)),
      max_eq_left (sub_nonneg.mpr h), min_eq_left (by linarith)]
    ring
  · rw [max_eq_right (by linarith : Real.log B - Real.log (size i) ≤ 0), mul_zero, sub_zero,
      min_eq_right (max_le (by linarith) (log_size_pos i).le)]

lemma sample_rampSum (K : Type) [Field K] [NumberField K] {B : ℝ} (hB : 1 ≤ B) :
    sample B (rampSum K) = (primeSum K B : ℂ) := by
  have h := (ramp_hasSum K (2 * Real.log B)).sub
    ((ramp_hasSum K (Real.log B)).mul_left (2 / (Real.sqrt B : ℂ)))
  rw [sample, rampSum_zero, zero_div, add_zero, ← h.tsum_eq, primeSum, Complex.ofReal_tsum]
  refine tsum_congr fun i => ?_
  rw [← ramp_difference hB i]
  push_cast
  ring

/- Extend the transform kernel by zero before translating it. This lets us use
translation invariance on the entire real line for both integrals and norms. -/
private def kernel (s : ℂ) : ℝ → ℂ :=
  (Ioi 0).indicator (fun t : ℝ => Complex.exp (-s * t) * base t)

private lemma shifted_kernel (s : ℂ) (i : Index K) (t : ℝ) :
    Complex.exp (-s * t) * ((mass i : ℂ) * ramp (size i) t) =
      primeSeries K s i * kernel s (t - Real.log (size i)) := by
  by_cases h : 0 < t - Real.log (size i)
  · rw [kernel, indicator_of_mem (mem_Ioi.mpr h), base, primeSeries, ramp, max_eq_left h.le]
    simp only [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_sub, Complex.ofReal_div,
      Complex.ofReal_ofNat]
    rw [show -s * t = -s * (Real.log (size i) : ℂ) + -s * (t - (Real.log (size i) : ℂ)) by ring,
      Complex.exp_add, neg_sub]
    ring
  · rw [kernel, indicator_of_notMem (mt mem_Ioi.mp h), ramp, max_eq_right (not_lt.mp h),
      mul_zero, Complex.ofReal_zero, mul_zero, mul_zero, mul_zero]

private lemma integrable_series {ι : Type} [Countable ι] {F : ι → ℝ → ℂ}
    (hf : ∀ i, Integrable (F i)) (hs : Summable (fun i => ∫ t, ‖F i t‖)) :
    Integrable (fun t => ∑' i, F i t) := by
  refine ⟨AEStronglyMeasurable.tsum fun i => (hf i).1, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  refine lt_of_le_of_lt (lintegral_mono (fun t => enorm_tsum_le_tsum_enorm)) ?_
  rw [lintegral_tsum (fun i => (hf i).aestronglyMeasurable.enorm)]
  simp_rw [← ofReal_integral_norm_eq_lintegral_enorm (hf _)]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => integral_nonneg (fun _ => norm_nonneg _)) hs]
  exact ENNReal.ofReal_lt_top

lemma transforms_rampSum {s v : ℂ} (hs : s.re = 2) (h : HasSum (primeSeries K s) v)
    (hb : ∀ z : ℂ, z.re = 2 → Transforms base z (1 / (z + 1/2)^2)) :
    Transforms (rampSum K) s (v / (s + 1/2)^2) := by
  have : Countable (Index K) := countable_univ_iff.mp <|
    (countable_iUnion fun n : ℕ => (finite_indices (K := K) n).countable).mono
      fun i _ => mem_iUnion.mpr ⟨size i, by simp⟩
  have hker : Integrable (kernel s) := (integrable_indicator_iff measurableSet_Ioi).mpr (hb s hs).1
  have heval : (∫ t, kernel s t) = 1 / (s + 1/2)^2 :=
    (integral_indicator measurableSet_Ioi).trans (hb s hs).2
  let F (i : Index K) (t : ℝ) := primeSeries K s i * kernel s (t - Real.log (size i))
  have heq : (Ioi 0).indicator (fun t : ℝ => Complex.exp (-s * t) * rampSum K t) =
      fun t => ∑' i, F i t := by
    funext t
    have he : Complex.exp (-s * t) * rampSum K t = ∑' i, F i t := by
      rw [rampSum, ← tsum_mul_left]
      exact tsum_congr fun i => shifted_kernel s i t
    rw [← he]
    by_cases ht : 0 < t
    · exact indicator_of_mem (mem_Ioi.mpr ht) _
    · rw [indicator_of_notMem (mt mem_Ioi.mp ht), rampSum_eq_zero_of_nonpos K (not_lt.mp ht), mul_zero]
  have hint : ∀ i, Integrable (F i) := fun i =>
    (hker.comp_sub_right (Real.log (size i))).const_mul _
  have hsum : Summable (fun i => ∫ t, ‖F i t‖) := by
    refine (h.summable.norm.mul_right (∫ t, ‖kernel s t‖)).congr fun i => ?_
    simp only [F, norm_mul, integral_const_mul]
    rw [integral_sub_right_eq_self (fun t => ‖kernel s t‖)]
  rw [Transforms, ← integrable_indicator_iff measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    heq]
  refine ⟨integrable_series hint hsum, (hasSum_integral_of_summable_integral_norm hint hsum).unique ?_⟩
  refine (h.div_const _).congr_fun fun i => ?_
  dsimp only [F]
  rw [integral_const_mul, integral_sub_right_eq_self, heval, mul_one_div]

end TorsionFields.PrimeEstimate
