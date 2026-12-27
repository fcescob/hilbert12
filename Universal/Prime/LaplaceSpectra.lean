import Universal.Prime.Basic

noncomputable section
namespace TorsionFields.PrimeEstimate.Family
open Filter MeasureTheory Set

private lemma shift_ne_zero {z : ℂ} (hz : z ≠ -1/2) : z + 1/2 ≠ 0 := by
  rwa [Ne, add_eq_zero_iff_eq_neg, ← neg_div]

private lemma shift_norm_le {z : ℂ} (hz : z.re ≤ 1/2) : ‖z + 1/2‖ ≤ ‖3/2 - z‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  norm_num
  nlinarith

/-- The factor `exp t` is harmless both on compact intervals and after multiplying
by the Laplace kernel on the line `re s = 2`. -/
private lemma norm_atom_le {z : ℂ} (hz : z.re ≤ 1/2) (hne : z ≠ -1/2)
    {t : ℝ} (ht : 0 ≤ t) : ‖atom z t‖ ≤ 4 * Real.exp t / ‖z + 1/2‖^2 := by
  have hp := norm_pos_iff.mpr (shift_ne_zero hne)
  have he : ‖Complex.exp (z * t)‖ ≤ Real.exp t := by
    rw [Complex.norm_exp, Real.exp_le_exp]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact mul_le_of_le_one_left ht (by linarith)
  have hn : ‖Complex.exp (-(t : ℂ) / 2)‖ ≤ 1 := by
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    simp
    linarith
  have hb : ‖base t‖ ≤ t := by
    rw [base, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht]
    exact mul_le_of_le_one_left ht hn
  have hd : 2 / (‖z + 1/2‖ * ‖3/2 - z‖) ≤ 2 / ‖z + 1/2‖^2 := by
    refine div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hp) ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_left (shift_norm_le hz) hp.le
  refine (norm_sub_le _ _).trans ?_
  rw [norm_div, norm_pow, norm_mul, norm_div, Complex.norm_two, norm_mul]
  calc
    _ ≤ (Real.exp t + 1) / ‖z + 1/2‖^2 + t * (2 / ‖z + 1/2‖^2) := by
      exact add_le_add (div_le_div_of_nonneg_right
        ((norm_sub_le _ _).trans (add_le_add he hn)) (sq_nonneg _))
        (mul_le_mul hb hd (by positivity) ht)
    _ = (Real.exp t + 1 + 2*t) / ‖z + 1/2‖^2 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith [Real.add_one_le_exp t]) (sq_nonneg _)

variable {ι : Type} (Z : Family ι)

private lemma term_le (h : Z.Regular) (i : ι) {t : ℝ} (ht : 0 ≤ t) :
    ‖(Z.mult i : ℂ) * atom (Z.loc i) t‖ ≤ Z.normTerm i * (4 * Real.exp t) := by
  rw [norm_mul, Complex.norm_natCast, normTerm, div_mul_eq_mul_div, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (norm_atom_le (h.1 i).1 (h.1 i).2 ht) (by positivity)

theorem hasSum_inverse (h : Z.Regular) {t : ℝ} (ht : 0 ≤ t) :
    HasSum (fun i => (Z.mult i : ℂ) * atom (Z.loc i) t) (Z.inverse t) :=
  ((h.2.mul_right (4 * Real.exp t)).of_norm_bounded (fun i => Z.term_le h i ht)).hasSum

theorem inverse_zero : Z.inverse 0 = 0 := by
  simp [inverse, atom, base]

theorem continuousOn_inverse (h : Z.Regular) : ContinuousOn Z.inverse (Ici 0) := by
  intro x hx
  have hc : ContinuousOn Z.inverse (Icc 0 (x+1)) := by
    refine continuousOn_tsum (f := fun i t => (Z.mult i : ℂ) * atom (Z.loc i) t)
      ?_ (h.2.mul_right (4 * Real.exp (x+1))) ?_
    · intro i
      simp only [atom, base, div_eq_mul_inv]
      fun_prop
    · intro i t ht
      refine (Z.term_le h i ht.1).trans ?_
      have hn : 0 ≤ Z.normTerm i := by unfold normTerm; positivity
      exact mul_le_mul_of_nonneg_left (by gcongr; exact ht.2) hn
  refine (hc x ⟨hx, by linarith⟩).mono_of_mem_nhdsWithin ?_
  exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (by linarith)))

theorem hasSum_samples (h : Z.Regular) {B : ℝ} (hB : 1 ≤ B)
    (hw : ∀ z : ℂ, sample B (atom z) = window B z) :
    HasSum (fun i => (Z.mult i : ℂ) * window B (Z.loc i)) (sample B Z.inverse) := by
  have ht := Real.log_nonneg hB
  have hsum := ((Z.hasSum_inverse h (t := 2 * Real.log B) (by positivity)).sub
    ((Z.hasSum_inverse h ht).mul_left (2 / (Real.sqrt B : ℂ)))).add
      ((Z.hasSum_inverse h le_rfl).div_const (B : ℂ))
  refine hsum.congr_fun fun i => ?_
  rw [← hw, sample]
  ring

theorem sample_inverse (h : Z.Regular) {B : ℝ} (hB : 1 ≤ B)
    (hw : ∀ z : ℂ, sample B (atom z) = window B z) :
    sample B Z.inverse = Z.samples B :=
  (Z.hasSum_samples h hB hw).tsum_eq.symm

private lemma mult_support (h : Z.Regular) (f : ι → ℂ) :
    Function.support (fun i => (Z.mult i : ℂ) * f i) ⊆ Function.support Z.normTerm := by
  intro i hi
  have hm : Z.mult i ≠ 0 := fun he => hi (by simp [he])
  exact div_ne_zero (Nat.cast_ne_zero.mpr hm)
    (pow_ne_zero _ (norm_ne_zero_iff.mpr (shift_ne_zero (h.1 i).2)))

variable (h : Z.Regular) {s : ℂ} (hs : s.re = 2)
  (ha : ∀ z : ℂ, z.re ≤ 1 → z ≠ -1/2 → Transforms (atom z) s (partialFraction z s/(s+1/2)^2))

include h hs ha

private theorem inverse_laplace_series :
    IntegrableOn (fun t : ℝ => Complex.exp (-s * t) * Z.inverse t) (Ioi 0) ∧
    HasSum (fun i => (Z.mult i : ℂ) * (partialFraction (Z.loc i) s / (s+1/2)^2))
      (∫ t : ℝ in Ioi 0, Complex.exp (-s * t) * Z.inverse t) := by
  let F (i : ι) (t : ℝ) := (Z.mult i : ℂ) * (Complex.exp (-s * t) * atom (Z.loc i) t)
  have hsum (t : ℝ) (ht : 0 ≤ t) :
      HasSum (fun i => F i t) (Complex.exp (-s * t) * Z.inverse t) :=
    ((Z.hasSum_inverse h ht).mul_left _).congr_fun fun i => mul_left_comm _ _ _
  have hbound (i : ι) (t : ℝ) (ht : 0 ≤ t) :
      ‖F i t‖ ≤ Z.normTerm i * (4 * Real.exp (-t)) := by
    dsimp only [F]
    rw [mul_left_comm, norm_mul, Complex.norm_exp]
    refine (mul_le_mul_of_nonneg_left (Z.term_le h i ht) (Real.exp_pos _).le).trans_eq ?_
    simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, hs]
    rw [show -t = -2 * t + t by ring, Real.exp_add]
    ring
  have hint : IntegrableOn (fun t : ℝ => 4 * Real.exp (-t)) (Ioi 0) :=
    (integrableOn_exp_neg_Ioi 0).const_mul _
  constructor
  · have hc : ContinuousOn (fun t : ℝ => Complex.exp (-s * t) * Z.inverse t) (Ioi 0) :=
      ContinuousOn.mul (by fun_prop) ((Z.continuousOn_inverse h).mono Ioi_subset_Ici_self)
    refine (hint.const_mul (∑' i, Z.normTerm i)).mono'
      (hc.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (hsum t ht.le).norm_le_of_bounded (h.2.hasSum.mul_right _) (fun i => hbound i t ht.le)
  · -- The index need not be countable; only the support of the majorant matters.
    let I := Function.support Z.normTerm
    let _ : Countable I := h.2.countable_support.to_subtype
    have hatom (i : ι) := ha (Z.loc i) (by linarith [(h.1 i).1]) (h.1 i).2
    have hseries : HasSum (fun i : I => ∫ t : ℝ in Ioi 0, F i t)
        (∫ t : ℝ in Ioi 0, Complex.exp (-s * t) * Z.inverse t) := by
      refine hasSum_integral_of_dominated_convergence (F := fun i : I => F i)
        (fun i : I => fun t => Z.normTerm i * (4 * Real.exp (-t))) ?_ ?_ ?_ ?_ ?_
      · exact fun i => ((hatom i).1.const_mul _).aestronglyMeasurable
      · intro i
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using hbound i t ht.le
      · exact Filter.Eventually.of_forall fun _ => (h.2.subtype I).mul_right _
      · simp_rw [tsum_mul_right]
        exact hint.const_mul _
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact (hasSum_subtype_iff_of_support_subset (Z.mult_support h
          (fun i => Complex.exp (-s * t) * atom (Z.loc i) t))).mpr (hsum t ht.le)
    refine (hasSum_subtype_iff_of_support_subset (Z.mult_support h _)).mp
      (hseries.congr_fun fun i => ?_)
    dsimp only [Function.comp_apply, F]
    rw [integral_const_mul, (hatom i).2]

theorem summable_eval : Summable fun i => (Z.mult i : ℂ) * partialFraction (Z.loc i) s := by
  have hn : s + 1/2 ≠ 0 := by
    intro he
    have := congrArg Complex.re he
    norm_num [hs] at this
  apply (summable_div_const_iff (pow_ne_zero 2 hn)).mp
  simpa only [mul_div_assoc] using (Z.inverse_laplace_series h hs ha).2.summable

theorem transforms_inverse : Transforms Z.inverse s (Z.eval s / (s+1/2)^2) := by
  obtain ⟨hint, hsum⟩ := Z.inverse_laplace_series h hs ha
  refine ⟨hint, ?_⟩
  rw [← hsum.tsum_eq, eval]
  simp_rw [← mul_div_assoc, tsum_div_const]

end TorsionFields.PrimeEstimate.Family
