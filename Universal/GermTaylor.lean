import Universal.GermTaylorBlocks

noncomputable section
open Filter Finset Complex
open scoped Classical Topology
namespace TorsionFields
namespace GermTaylor

lemma zpow_jet (σ : Gal(ℂ/ℚ)) (m : ℤ) : Jet σ 1 (fun q => q ^ m) (fun q => q ^ m) := by
  have ha : AnalyticAt ℂ (fun q : ℂ => q ^ m) 1 := analyticAt_id.zpow one_ne_zero
  refine ⟨ha, ha, fun n => ?_⟩
  have he := iteratedDerivWithin_zpow m n isOpen_univ (Set.mem_univ (1 : ℂ))
  simp only [iteratedDerivWithin_univ, one_zpow, mul_one] at he
  rw [he]
  exact Aligned.prod fun i _ => (Aligned.int σ m).sub (Aligned.nat σ i)

lemma W_jet (σ : Gal(ℂ/ℚ)) (k : ℕ) : Jet σ 1 (fun q => W q k) (fun q => W q k) := by
  unfold W
  apply Jet.prod
  intro j _
  have h := Jet.const 1 (Aligned.one σ)
  simpa only [zpow_neg, zpow_natCast] using
    (h.sub (zpow_jet σ j)).mul (h.sub (zpow_jet σ (-j)))

/-- Lower bounds on the order of vanishing at 1, expressed using derivatives. -/
private def Vanishes (n : ℕ) (f : ℂ → ℂ) :=
  AnalyticAt ℂ f 1 ∧ ∀ j < n, iteratedDeriv j f 1 = 0

private lemma Vanishes.mul {r s : ℕ} {f g : ℂ → ℂ} (hf : Vanishes r f) (hg : Vanishes s g) :
    Vanishes (r+s) (fun q => f q * g q) := by
  refine ⟨hf.1.mul hg.1, fun j hj => ?_⟩
  rw [iteratedDeriv_fun_mul hf.1.contDiffAt hg.1.contDiffAt]
  apply sum_eq_zero
  intro i hi
  rw [mem_range] at hi
  by_cases h : i < r
  · rw [hf.2 i h, mul_zero, zero_mul]
  · rw [hg.2 (j-i) (by omega), mul_zero]

private lemma Vanishes.simple {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 1) (h : f 1 = 0) :
    Vanishes 1 f := by
  refine ⟨hf, fun j hj => ?_⟩
  simpa only [show j = 0 by omega, iteratedDeriv_zero] using h

private lemma W_prod_vanish (s : Finset ℕ) :
    Vanishes (2 * s.card) (fun q => ∏ i ∈ s, (1 - q^i) * (1 - (q^i)⁻¹)) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [card_empty, mul_zero, prod_empty]
    exact ⟨analyticAt_const, fun _ hj => False.elim (Nat.not_lt_zero _ hj)⟩
  | @insert i s hi ih =>
    have hp : AnalyticAt ℂ (fun q : ℂ => q^i) 1 := by fun_prop
    have h1 : Vanishes 1 (fun q => 1 - q^i) :=
      Vanishes.simple (analyticAt_const.sub hp) (by simp)
    have h2 : Vanishes 1 (fun q => 1 - (q^i)⁻¹) :=
      Vanishes.simple (analyticAt_const.sub (hp.inv (by simp))) (by simp)
    simp only [prod_insert hi, card_insert_of_notMem hi, show 2 * (s.card + 1) = 1+1 + 2*s.card by omega]
    exact (h1.mul h2).mul ih

lemma W_deriv_zero {k j : ℕ} (hj : j < 2 * (k-1)) :
    iteratedDeriv j (fun q => W q k) 1 = 0 := by
  exact (W_prod_vanish (Ico 1 k)).2 j (by rwa [Nat.card_Ico])

lemma term_q_analytic (k : ℕ) (X w : ℂ) {q : ℂ} (hq : q ≠ 0) :
    AnalyticAt ℂ (fun z => term k X z w) q := by
  unfold term
  split_ifs
  · refine (analyticAt_const.mul ?_).mul analyticAt_const
    unfold W
    apply Finset.analyticAt_fun_prod
    intro i _
    have hp : AnalyticAt ℂ (fun z : ℂ => z^i) q := by fun_prop
    exact (analyticAt_const.sub hp).mul (analyticAt_const.sub (hp.inv (pow_ne_zero i hq)))
  · exact analyticAt_const

private lemma deriv_limit {ι : Type} {L : Filter ι} {U : Set ℂ} {F : ι → ℂ → ℂ} {f : ℂ → ℂ}
    (h : TendstoLocallyUniformlyOn F f L U) (hF : ∀ i, AnalyticOnNhd ℂ (F i) U)
    (hU : IsOpen U) (j : ℕ) :
    TendstoLocallyUniformlyOn (fun i => iteratedDeriv j (F i)) (iteratedDeriv j f) L U := by
  induction j with
  | zero => simpa only [iteratedDeriv_zero] using h
  | succ j ih =>
    have ha (i : ι) (q : ℂ) (hq : q ∈ U) : AnalyticAt ℂ (iteratedDeriv j (F i)) q := by
      clear ih
      induction j with
      | zero => simpa only [iteratedDeriv_zero] using hF i q hq
      | succ j ih => rw [iteratedDeriv_succ]; exact ih.deriv
    simp only [iteratedDeriv_succ]
    exact ih.deriv (.of_forall fun i q hq => (ha i q hq).differentiableAt.differentiableWithinAt) hU

private lemma deriv_hasSum {U : Set ℂ} {F : ℕ → ℂ → ℂ} (h : SummableLocallyUniformlyOn F U)
    (hF : ∀ i, AnalyticOnNhd ℂ (F i) U) (hU : IsOpen U) (h1 : 1 ∈ U) (j : ℕ) :
    HasSum (fun k => iteratedDeriv j (F k) 1) (iteratedDeriv j (fun q => ∑' k, F k q) 1) := by
  have ht := hasSumLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp h.hasSumLocallyUniformlyOn
  have ha (s : Finset ℕ) : AnalyticOnNhd ℂ (fun q => ∑ k ∈ s, F k q) U :=
    s.analyticOnNhd_fun_sum fun k _ => hF k
  have hd := (deriv_limit ht ha hU j).tendsto_at h1
  rw [HasSum]
  exact hd.congr' (.of_forall fun s => iteratedDeriv_fun_sum fun k _ => (hF k 1 h1).contDiffAt)

/-- The order-j q derivative of an individual summand. -/
def level (j k : ℕ) (X w : ℂ) : ℂ :=
  if 2 ≤ k then (d k : ℂ) * iteratedDeriv j (fun q => W q k) 1 * B k X w else 0

lemma term_deriv (j k : ℕ) (X w : ℂ) :
    iteratedDeriv j (fun q => term k X q w) 1 = level j k X w := by
  unfold term level
  split_ifs
  · rw [iteratedDeriv_mul_const_field, iteratedDeriv_const_mul_field]
  · simp

lemma level_mixed (σ : Gal(ℂ/ℚ)) (j k : ℕ) : Mixed σ (level j k) (level j k) := by
  unfold level
  split_ifs
  · have hd : Aligned σ (d k) (d k) := by
      unfold d Hilbert12.TorsionSeparation.factorialCoeff
      push_cast
      exact (Aligned.one σ).div (Aligned.nat σ _)
    exact (Mixed.const (hd.mul ((W_jet σ k).coeff j))).mul (B_mixed σ k)
  · exact Mixed.const (Aligned.zero σ)

/-- Only levels through 1 + ⌊j/2⌋ are needed. -/
def finitePart (j : ℕ) (X w : ℂ) : ℂ :=
  iteratedDeriv j (fun q : ℂ => 2 + q) 1 + ∑ k ∈ range (j/2 + 2), level j k X w

lemma finitePart_mixed (σ : Gal(ℂ/ℚ)) (j : ℕ) : Mixed σ (finitePart j) (finitePart j) := by
  unfold finitePart
  apply Mixed.add
  · have h2 : Aligned σ 2 2 := by simpa using Aligned.nat σ 2
    exact Mixed.const (((Jet.const 1 h2).add (Jet.id (Aligned.one σ))).coeff j)
  · apply Mixed.sum
    exact fun k _ => level_mixed σ j k

variable (hs : SummableLocallyUniformlyOn
  (fun k (z : ℂ × ℂ × ℂ) => term k z.1 z.2.1 z.2.2) domain)
include hs in
lemma germ_deriv_q (j : ℕ) {X w : ℂ} (hx : ‖X‖ < 1) (hw : w ∈ slit) :
    iteratedDeriv j (fun q => germ X q w) 1 = finitePart j X w := by
  let U := {q : ℂ | q ≠ 0}
  have hopen : IsOpen U := isOpen_ne_fun continuous_id continuous_const
  have h1 : 1 ∈ U := one_ne_zero
  have hs' : SummableLocallyUniformlyOn (fun k q => term k X q w) U :=
    hs.comp (fun q => (X,q,w)) (fun _ h => ⟨hx, h, hw⟩) (by fun_prop)
  have ht (k : ℕ) : AnalyticOnNhd ℂ (fun q => term k X q w) U :=
    fun _ h => term_q_analytic k X w h
  have ha : AnalyticAt ℂ (fun q => ∑' k, term k X q w) 1 :=
    (hs'.differentiableOn hopen fun k q hq => (ht k q hq).differentiableAt).analyticOnNhd hopen 1 h1
  have hsum := deriv_hasSum hs' ht hopen h1 j
  simp only [term_deriv] at hsum
  unfold germ finitePart
  rw [iteratedDeriv_fun_add (by fun_prop) ha.contDiffAt, ← hsum.tsum_eq]
  congr 1
  apply tsum_eq_sum
  intro k hk
  rw [mem_range] at hk
  simp only [level, W_deriv_zero (k := k) (j := j) (by omega), mul_zero, zero_mul, ite_self]

private lemma disk_nhds {r : ℝ} (hr : 0 < r) : {z : ℂ | ‖z‖ < r} ∈ 𝓝 (0 : ℂ) := by
  simpa only [Metric.ball, dist_zero_right] using Metric.ball_mem_nhds (0 : ℂ) hr

private lemma slit_nhds : slit ∈ 𝓝 (0 : ℂ) := by
  have h : ContinuousAt (fun w : ℂ => -I * (1 - 2*w)) 0 := by fun_prop
  exact inter_mem (disk_nhds (r := 2) (by norm_num))
    (h (isOpen_slitPlane.mem_nhds (by simp [mem_slitPlane_iff])))

include hs in
lemma mixed_deriv_finite (i j k : ℕ) :
    iteratedDeriv i (fun X => iteratedDeriv k (fun w => iteratedDeriv j
      (fun q => germ X q w) 1) 0) 0 =
      iteratedDeriv i (fun X => iteratedDeriv k (finitePart j X) 0) 0 := by
  apply Filter.EventuallyEq.iteratedDeriv_eq
  filter_upwards [disk_nhds zero_lt_one] with X hx
  apply Filter.EventuallyEq.iteratedDeriv_eq
  filter_upwards [slit_nhds] with w hw using germ_deriv_q hs j hx hw

end GermTaylor

/-- All Taylor coefficients of the actual germ at (0,1,0) are rational. Derivatives
are taken first in q, then in w, then in X. -/
theorem germ_taylor_rational
    (hfix : ∀ z : ℂ, IsAlgebraic ℚ z → (∀ σ : Gal(ℂ/ℚ), σ z = z) → ∃ q : ℚ, (q : ℂ) = z)
    (hs : SummableLocallyUniformlyOn
      (fun k (z : ℂ × ℂ × ℂ) => term k z.1 z.2.1 z.2.2) domain)
    (i j k : ℕ) :
    iteratedDeriv i (fun X => iteratedDeriv k (fun w => iteratedDeriv j
      (fun q => germ X q w) 1) 0) 0 / ((i.factorial : ℂ) * j.factorial * k.factorial) ∈
      Set.range (algebraMap ℚ ℂ) := by
  rw [GermTaylor.mixed_deriv_finite hs]
  have h (σ : Gal(ℂ/ℚ)) := (((GermTaylor.finitePart_mixed σ j).coeff k).coeff i).div
    (((GermTaylor.Aligned.nat σ i.factorial).mul (.nat σ j.factorial)).mul (.nat σ k.factorial))
  exact hfix _ (h 1).alg fun σ => (h σ).map

end TorsionFields
