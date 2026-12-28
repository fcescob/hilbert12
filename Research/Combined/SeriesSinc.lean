import Research.Combined.Tests
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! Entire cardinal interpolation of a bounded row. The expression uses the Taylor
series even at the nodes; only the convergence estimate uses the sine quotient. -/
noncomputable section
namespace TorsionFields.Combined
open Hilbert12 Hilbert12.AnalyticExpression Filter Metric
open scoped Real

/-- The normalized squared sinc kernel with its removable value at zero. -/
def sincKernel (z : ℂ) : ℂ := dslope Complex.sin 0 (z * π) ^ 2

/-- The cardinal series for the extension of a row by zero to the negative integers. -/
def sincInterpolation (f : ℕ → ℂ) (z : ℂ) : ℂ := ∑' n, f n * sincKernel (z - n)

private lemma sinc_zero : dslope Complex.sin 0 0 = 1 := by
  rw [dslope_same, Complex.deriv_sin, Complex.cos_zero]

private lemma sinc_quotient {z : ℂ} (hz : z ≠ 0) :
    dslope Complex.sin 0 z = Complex.sin z / z := by
  rw [dslope_of_ne _ hz, slope_def_field, Complex.sin_zero, sub_zero, sub_zero]

private lemma sinc_hasSum (z : ℂ) :
    HasSum (fun j : ℕ => (-1) ^ j * z ^ (2 * j) / ((2 * j + 1).factorial : ℂ))
      (dslope Complex.sin 0 z) := by
  by_cases hz : z = 0
  · subst z
    rw [sinc_zero]
    convert hasSum_ite_eq 0 (1 : ℂ) using 1
    funext j
    cases j with
    | zero => simp
    | succ j => simp [zero_pow (by positivity : 2 * (j + 1) ≠ 0)]
  rw [sinc_quotient hz]
  convert (Complex.hasSum_sin z).div_const z using 1
  funext j
  rw [pow_succ, ← mul_assoc, div_right_comm, mul_div_cancel_right₀ _ hz]

private lemma sinc_diff : Differentiable ℂ (dslope Complex.sin 0) :=
  differentiableOn_univ.mp ((Complex.differentiableOn_dslope univ_mem).mpr
    Complex.differentiable_sin.differentiableOn)

private lemma sinc_shift_diff : Differentiable ℂ (fun z : ℂ => dslope Complex.sin 0 (z * π)) :=
  sinc_diff.comp (differentiable_id.mul_const _)

lemma differentiable_sincKernel : Differentiable ℂ sincKernel := sinc_shift_diff.pow 2

private lemma sinc_off_node {m n : ℕ} (hmn : m ≠ n) :
    dslope Complex.sin 0 (((m : ℂ) - n) * π) = 0 := by
  have h : (m : ℂ) - n ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hmn)
  rw [sinc_quotient (mul_ne_zero h (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)),
    sub_mul, Complex.sin_antiperiodic.sub_nat_mul_eq, Complex.sin_nat_mul_pi, mul_zero, zero_div]

lemma sincInterpolation_natCast (f : ℕ → ℂ) (m : ℕ) : sincInterpolation f m = f m := by
  unfold sincInterpolation
  rw [tsum_eq_single m]
  · simp [sincKernel]
  · intro n hn
    simp [sincKernel, sinc_off_node (Ne.symm hn)]

private lemma deriv_sincKernel_node (m n : ℕ) : deriv sincKernel ((m : ℂ) - n) = 0 := by
  rcases eq_or_ne m n with rfl | h
  · have heven : (fun z => sincKernel (-z)) = sincKernel := by
      funext z
      unfold sincKernel
      rw [neg_mul]
      by_cases hz : z * (π : ℂ) = 0
      · rw [hz, neg_zero]
      rw [sinc_quotient hz, sinc_quotient (neg_ne_zero.mpr hz), Complex.sin_neg, neg_div_neg_eq]
    have hd := deriv_comp_neg sincKernel 0
    rw [heven, neg_zero] at hd
    rw [sub_self]
    exact CharZero.eq_neg_self_iff.mp hd
  · simpa [sinc_off_node h] using!
      ((sinc_shift_diff ((m : ℂ) - n)).hasDerivAt.pow 2).deriv

variable {f : ℕ → ℂ}

private lemma sinc_term_diff (f : ℕ → ℂ) (n : ℕ) :
    Differentiable ℂ (fun z : ℂ => f n * sincKernel (z - n)) :=
  (differentiable_sincKernel.comp (differentiable_id.sub_const _)).const_mul _

/-- On a unit ball only finitely many nodes need individual bounds. The sine
numerator has the same norm at every translate, and the remaining tail is O(n⁻²). -/
private lemma sinc_majorant (hb : ∃ M : ℝ, ∀ n, ‖f n‖ ≤ M) (c : ℂ) :
    ∃ u : ℕ → ℝ, Summable u ∧
      ∀ n (z : ℂ), z ∈ ball c 1 → ‖f n * sincKernel (z - n)‖ ≤ u n := by
  obtain ⟨M, hM⟩ := hb
  have hM₀ := (norm_nonneg _).trans (hM 0)
  have hc := isCompact_closedBall c 1
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuousOn
    (f := fun z : ℂ => Complex.sin (z * π)) (by fun_prop)
  choose C hC using fun n => hc.exists_bound_of_continuousOn (sinc_term_diff f n).continuous.continuousOn
  let v : ℕ → ℝ := fun n => (M * (B * 2) ^ 2) * ((n : ℝ) ^ 2)⁻¹
  let u := fun n : ℕ => if 2 * (‖c‖ + 1) < (n : ℝ) then v n else C n
  have hu : u =ᶠ[atTop] v := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (2 * (‖c‖ + 1)))]
      with n hn using ite_eq_left hn
  refine ⟨u, (summable_congr_atTop hu).mpr
    ((Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)).mul_left _), fun n z hz => ?_⟩
  by_cases hn : 2 * (‖c‖ + 1) < (n : ℝ)
  · rw [show u n = v n from ite_eq_left hn]
    have hn' : 0 < (n : ℝ) / 2 := by linarith [norm_nonneg c]
    have hden : (n : ℝ) / 2 ≤ ‖(z - (n : ℂ)) * π‖ := by
      rw [norm_mul, Complex.norm_of_nonneg Real.pi_pos.le]
      refine le_trans ?_ (le_mul_of_one_le_right (norm_nonneg _) (by linarith [Real.two_le_pi]))
      have h := norm_sub_norm_le (n : ℂ) z
      rw [Complex.norm_natCast, norm_sub_rev] at h
      have hz' := mem_ball.mp hz
      rw [dist_eq_norm_sub] at hz'
      linarith [norm_sub_norm_le z c]
    have hs : ‖dslope Complex.sin 0 ((z - (n : ℂ)) * π)‖ ≤ B * 2 / n := by
      rw [sinc_quotient (norm_pos_iff.mp (hn'.trans_le hden)), norm_div,
        sub_mul, Complex.sin_antiperiodic.sub_nat_mul_eq, norm_mul, norm_pow,
        norm_neg, norm_one, one_pow, one_mul, ← div_div_eq_mul_div]
      have hBz := hB z (ball_subset_closedBall hz)
      rw [sub_mul] at hden
      exact div_le_div₀ ((norm_nonneg _).trans hBz) hBz hn' hden
    rw [norm_mul, sincKernel, norm_pow]
    refine (mul_le_mul (hM n) (pow_le_pow_left₀ (norm_nonneg _) hs 2) (by positivity) hM₀).trans ?_
    rw [div_pow, div_eq_mul_inv, ← mul_assoc]
  · rw [show u n = C n from ite_eq_right hn]
    exact hC n z (ball_subset_closedBall hz)

lemma summable_sincInterpolation (hb : ∃ M : ℝ, ∀ n, ‖f n‖ ≤ M) (z : ℂ) :
    Summable (fun n => f n * sincKernel (z - n)) := by
  obtain ⟨u, hu, h⟩ := sinc_majorant hb z
  exact hu.of_norm_bounded fun n => h n z (mem_ball_self one_pos)

lemma differentiable_sincInterpolation (hb : ∃ M : ℝ, ∀ n, ‖f n‖ ≤ M) :
    Differentiable ℂ (sincInterpolation f) := by
  intro z
  obtain ⟨u, hu, h⟩ := sinc_majorant hb z
  exact (Complex.differentiableOn_tsum_of_summable_norm hu
    (fun n => (sinc_term_diff f n).differentiableOn) isOpen_ball h).differentiableAt
      (ball_mem_nhds z one_pos)

lemma deriv_sincInterpolation_natCast (hb : ∃ M : ℝ, ∀ n, ‖f n‖ ≤ M) (m : ℕ) :
    deriv (sincInterpolation f) m = 0 := by
  obtain ⟨u, hu, h⟩ := sinc_majorant hb m
  have hd := Complex.hasSum_deriv_of_summable_norm hu
    (fun n => (sinc_term_diff f n).differentiableOn) isOpen_ball h (mem_ball_self one_pos)
  have hzero (n : ℕ) : deriv (fun z : ℂ => f n * sincKernel (z - n)) m = 0 := by
    have ht := (differentiable_sincKernel ((m : ℂ) - n)).hasDerivAt
    simpa only [deriv_sincKernel_node, mul_zero] using
      ((ht.comp_sub_const (m : ℂ) (n : ℂ)).const_mul (f n)).deriv
  simpa only [hzero, tsum_zero] using! hd.tsum_eq.symm

private def sincSeries (t : AnalyticExpression 1 2) : AnalyticExpression 1 1 :=
  let d : IndexExpression 2 := .mul (.numeral 2) (.variable 0)
  .series (.mul (.mul (.pow (.neg (.rational 1)) (.variable 0)) (.pow t d))
    (.inv (.index (.factorial (.add d (.numeral 1))))))

private lemma evaluates_sincSeries {x : Fin 1 → ℂ} {s : Fin 1 → ℕ} {t : AnalyticExpression 1 2}
    {z : ℂ} (h : ∀ j, Evaluates x t (Fin.cons j s) z) :
    Evaluates x (sincSeries t) s (dslope Complex.sin 0 z) := by
  refine Evaluates.series (values := fun j : ℕ =>
    (-1) ^ j * z ^ (2 * j) / ((2 * j + 1).factorial : ℂ)) (fun j => ?_) (sinc_hasSum z)
  have h1 : Evaluates x (.rational 1) (Fin.cons j s) 1 := by
    simpa only [Rat.cast_one] using Evaluates.rational (input := x) 1 (Fin.cons j s)
  rw [div_eq_mul_inv]
  let d : IndexExpression 2 := .mul (.numeral 2) (.variable 0)
  exact Evaluates.mul (Evaluates.mul (Evaluates.pow (.variable 0) (.neg h1))
    (Evaluates.pow d (h j))) (Evaluates.inv
      (Evaluates.index (.factorial (.add d (.numeral 1))) _)
      (by exact_mod_cast Nat.factorial_ne_zero (2 * j + 1)))

/-- A single closed expression, with no division by a coordinate even at a sample point. -/
theorem Row.sincInterpolation_expression (hf : Row f) (hb : ∃ M : ℝ, ∀ n, ‖f n‖ ≤ M) :
    ∃ e : AnalyticExpression 1 0, ∀ x : Fin 1 → ℂ, e.EvaluatesAt x (sincInterpolation f (x 0)) := by
  obtain ⟨a, ha⟩ := hf
  let t : AnalyticExpression 1 2 := .mul (.add (.coordinate 0) (.neg (.index (.variable 1))))
    piExpression
  refine ⟨.series (.mul (a.renameCoordinates Fin.elim0) (.pow (sincSeries t) (.numeral 2))),
    fun x => Evaluates.series (values := fun n => f n * sincKernel (x 0 - n))
      (fun n => ?_) (summable_sincInterpolation hb (x 0)).hasSum⟩
  have h : Evaluates (x ∘ (Fin.elim0 : Fin 0 → Fin 1)) a (Fin.cons n Fin.elim0) (f n) := by
    rw [show x ∘ (Fin.elim0 : Fin 0 → Fin 1) = Fin.elim0 by funext i; exact Fin.elim0 i,
      show Fin.cons n (Fin.elim0 : Fin 0 → ℕ) = ![n] by funext i; fin_cases i; rfl]
    exact ha n
  refine Evaluates.mul (Evaluates.renameCoordinates (ρ := Fin.elim0) h)
    (Evaluates.pow (.numeral 2) (evaluates_sincSeries (z := (x 0 - n) * π) (fun j => ?_)))
  rw [sub_eq_add_neg]
  exact Evaluates.mul (Evaluates.add (Evaluates.coordinate 0 _)
    (Evaluates.neg (Evaluates.index (.variable 1) _))) (evaluates_piExpression _ _)

theorem Row.exists_entire_interpolation (hf : Row f) (hb : ∃ M : ℝ, ∀ n, ‖f n‖ ≤ M) :
    ∃ H : ℂ → ℂ, ∃ e : AnalyticExpression 1 0, Differentiable ℂ H ∧
      (∀ n : ℕ, H n = f n) ∧ ∀ x : Fin 1 → ℂ, e.EvaluatesAt x (H (x 0)) := by
  obtain ⟨e, he⟩ := hf.sincInterpolation_expression hb
  exact ⟨sincInterpolation f, e, differentiable_sincInterpolation hb, sincInterpolation_natCast f, he⟩

end TorsionFields.Combined
