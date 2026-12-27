import Universal.Forms

noncomputable section
open Metric Filter
open scoped NNReal ENNReal Topology
namespace TorsionFields

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {x : E} {R C : ℝ} {f : E → ℂ}

/- For several variables we need a common radius for the Fréchet Taylor series,
not just convergence of the restrictions to complex lines. Each differentiation
costs a strip of width δ and a factor 2/δ by the Schwarz lemma. -/
private lemma deriv_bound (hf : AnalyticOnNhd ℂ f (ball x R))
    (hb : ∀ z ∈ ball x R, ‖f z‖ ≤ C) {δ : ℝ} (hd : 0 < δ) (n : ℕ)
    {y : E} (hy : dist y x + n * δ < R) :
    ‖iteratedFDeriv ℂ n f y‖ ≤ C * (2 / δ)^n := by
  induction n generalizing y with
  | zero =>
    simpa using hb y (by simpa using hy)
  | succ n ih =>
    rw [Nat.cast_succ] at hy
    have hsub {z : E} (hz : z ∈ ball y δ) : dist z x + n * δ < R := by
      rw [mem_ball] at hz
      linarith [dist_triangle z y x]
    have hder : DifferentiableOn ℂ (iteratedFDeriv ℂ n f) (ball y δ) := by
      refine (hf.iteratedFDeriv n).differentiableOn.mono ?_
      intro z hz
      rw [mem_ball]
      exact lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) (hsub hz)
    let M := C * (2 / δ)^n
    have hmap : Set.MapsTo (iteratedFDeriv ℂ n f) (ball y δ)
        (closedBall (iteratedFDeriv ℂ n f y) (2 * M)) := by
      intro z hz
      rw [mem_closedBall, dist_eq_norm, two_mul]
      exact (norm_sub_le _ _).trans
        (add_le_add (ih (hsub hz)) (ih (hsub (mem_ball_self hd))))
    rw [← norm_fderiv_iteratedFDeriv]
    refine (Complex.norm_fderiv_le_div_of_mapsTo_ball hder hmap hd).trans_eq ?_
    unfold M
    ring

private def jointTaylor (f : E → ℂ) (x : E) : FormalMultilinearSeries ℂ E ℂ :=
  fun n => (n.factorial : ℂ)⁻¹ • iteratedFDeriv ℂ n f x

private lemma jointTaylor_bound (hR : 0 < R) (hf : AnalyticOnNhd ℂ f (ball x R))
    (hb : ∀ z ∈ ball x R, ‖f z‖ ≤ C) (n : ℕ) :
    ‖jointTaylor f x n‖ ≤ C * (4 * Real.exp 1 / R)^n := by
  rw [jointTaylor, norm_smul, norm_inv, Complex.norm_natCast]
  by_cases hn : n = 0
  · subst n
    simpa using hb x (mem_ball_self hR)
  have hn' : 0 < (n : ℝ) := by positivity
  have hC := (norm_nonneg _).trans (hb x (mem_ball_self hR))
  let δ := R / (2 * (n : ℝ))
  have hd : 0 < δ := by unfold δ; positivity
  have hy : dist x x + n * δ < R := by
    rw [dist_self, zero_add, show (n : ℝ) * δ = R / 2 by unfold δ; field_simp]
    linarith
  calc
    _ ≤ (n.factorial : ℝ)⁻¹ * (C * (2 / δ)^n) :=
      mul_le_mul_of_nonneg_left (deriv_bound hf hb hd n hy) (by positivity)
    _ = C * (4 / R)^n * ((n : ℝ)^n / (n.factorial : ℝ)) := by
      rw [show 2 / δ = (4 / R) * (n : ℝ) by unfold δ; field_simp; norm_num, mul_pow]
      ring
    _ ≤ C * (4 / R)^n * Real.exp n := mul_le_mul_of_nonneg_left
      (Real.pow_div_factorial_le_exp _ hn'.le _) (by positivity)
    _ = _ := by
      rw [show Real.exp n = Real.exp 1 ^ n by rw [← Real.exp_nat_mul, mul_one],
        mul_assoc, ← mul_pow, div_mul_eq_mul_div]

private lemma radius_bound {p : FormalMultilinearSeries ℂ E ℂ} {A : ℝ} {r : ℝ≥0}
    (hr : A * r = 1) (hb : ∀ n, ‖p n‖ ≤ C * A^n) : (r : ℝ≥0∞) ≤ p.radius := by
  refine p.le_radius_of_bound C fun n => ?_
  refine (mul_le_mul_of_nonneg_right (hb n) (by positivity : 0 ≤ (r : ℝ)^n)).trans_eq ?_
  rw [mul_assoc, ← mul_pow, hr, one_pow, mul_one]

/-- The diagonal of the Taylor series initially represents `f` as a germ. The identity
principle continues this equality to every smaller ball on which the series converges. -/
private lemma jointTaylor_onBall (hf : AnalyticOnNhd ℂ f (ball x R)) {r : ℝ≥0}
    (hr : 0 < (r : ℝ)) (hl : (r : ℝ) ≤ R) (hc : (r : ℝ≥0∞) ≤ (jointTaylor f x).radius) :
    HasFPowerSeriesOnBall f (jointTaylor f x) x r := by
  let p := jointTaylor f x
  let g (z : E) := p.sum (z - x)
  have hr' : 0 < (r : ℝ≥0∞) := by exact_mod_cast (show 0 < r from hr)
  have h : HasFPowerSeriesOnBall g p x r := by
    refine ⟨hc, hr', fun {y} hy => ?_⟩
    unfold g
    rw [add_sub_cancel_left]
    exact p.hasSum (eball_subset_eball hc hy)
  obtain ⟨q, s, hq⟩ := hf x (mem_ball_self (hr.trans_le hl))
  apply h.congr
  refine h.analyticOnNhd.eqOn_of_preconnected_of_eventuallyEq ?_ ?_ (mem_eball_self hr') ?_
  · rw [eball_coe]
    exact hf.mono (ball_subset_ball hl)
  · rw [eball_coe]
    exact (convex_ball x (r : ℝ)).isPreconnected
  · filter_upwards [h.eventually_hasSum_sub, hq.eventually_hasSum_sub] with z h₁ h₂
    refine h₁.unique ?_
    convert! h₂ using 1
    funext n
    change (n.factorial : ℂ)⁻¹ • iteratedFDeriv ℂ n f x (fun _ => z - x) = _
    rw [← hq.factorial_smul, smul_comm, ← smul_assoc, nsmul_eq_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr n.factorial_ne_zero), one_smul]

private lemma normal_sum_onBall {p : ℕ → FormalMultilinearSeries ℂ E ℂ}
    {g : ℕ → E → ℂ} {u : ℕ → ℝ} {r : ℝ≥0} {A : ℝ} (hA : 0 < A) (hr : A * r = 1)
    (hu : Summable u) (hu' : 0 ≤ u) (hp : ∀ k, HasFPowerSeriesOnBall (g k) (p k) x r)
    (hb : ∀ k n, ‖p k n‖ ≤ u k * A^n) : AnalyticAt ℂ (fun z => ∑' k, g k z) x := by
  let P : FormalMultilinearSeries ℂ E ℂ := fun n => ∑' k, p k n
  have hs (n : ℕ) : Summable (fun k => ‖p k n‖) :=
    .of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => hb k n) (hu.mul_right _)
  have hP : (r : ℝ≥0∞) ≤ P.radius := by
    apply radius_bound (C := ∑' k, u k) hr
    intro n
    refine (norm_tsum_le_tsum_norm (hs n)).trans ?_
    rw [← hu.tsum_mul_right]
    exact (hs n).tsum_le_tsum (fun k => hb k n) (hu.mul_right _)
  refine ⟨P, r, hP, (hp 0).r_pos, fun {y} hy => ?_⟩
  have hy' : A * ‖y‖ < 1 := by
    rw [eball_coe, mem_ball, dist_zero_right] at hy
    exact (mul_lt_mul_of_pos_left hy hA).trans_eq hr
  let t (i : ℕ × ℕ) := p i.1 i.2 (fun _ => y)
  have ht : Summable t := by
    have hgeo := summable_geometric_of_lt_one (by positivity) hy'
    refine .of_norm_bounded (hu.mul_of_nonneg hgeo hu' (fun _ => by exact pow_nonneg (by positivity) _)) ?_
    rintro ⟨k, n⟩
    calc
      _ ≤ ‖p k n‖ * ‖y‖^n := by
        simpa [t] using (p k n).le_opNorm (fun _ => y)
      _ ≤ u k * A^n * ‖y‖^n := mul_le_mul_of_nonneg_right (hb k n) (by positivity)
      _ = u k * (A * ‖y‖)^n := by rw [mul_pow, mul_assoc]
  have hrows : HasSum (fun k => g k (x+y)) (∑' i, t i) :=
    ht.hasSum.prod_fiberwise (fun k => (hp k).hasSum hy)
  rw [hrows.tsum_eq]
  have hswap : HasSum (fun i : ℕ × ℕ => t (i.2, i.1)) (∑' i, t i) :=
    (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr ht.hasSum
  exact hswap.prod_fiberwise fun n => ContinuousMultilinearMap.hasSum_eval
    (hs n).of_norm.hasSum (fun _ => y)

/-- A normally convergent series on a ball is jointly analytic at its center. -/
theorem analyticAt_tsum_of_ball_bound {g : ℕ → E → ℂ} {u : ℕ → ℝ}
    (hR : 0 < R) (hu : Summable u) (hf : ∀ k, AnalyticOnNhd ℂ (g k) (ball x R))
    (hb : ∀ k z, z ∈ ball x R → ‖g k z‖ ≤ u k) :
    AnalyticAt ℂ (fun z => ∑' k, g k z) x := by
  let A := 4 * Real.exp 1 / R
  have hA : 0 < A := by unfold A; positivity
  let r : ℝ≥0 := ⟨A⁻¹, by positivity⟩
  have hr : A * r = 1 := mul_inv_cancel₀ hA.ne'
  have hr' : 0 < (r : ℝ) := inv_pos.mpr hA
  have hl : (r : ℝ) ≤ R := by
    apply le_of_mul_le_mul_left _ hA
    rw [hr, show A * R = 4 * Real.exp 1 by unfold A; rw [div_mul_cancel₀ _ hR.ne']]
    linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)]
  have hpos : 0 ≤ u := fun k => (norm_nonneg _).trans (hb k x (mem_ball_self hR))
  have hbound := fun k => jointTaylor_bound hR (hf k) (hb k)
  exact normal_sum_onBall hA hr hu hpos (fun k => jointTaylor_onBall (hf k) hr' hl
    (radius_bound hr (hbound k))) hbound

end TorsionFields
