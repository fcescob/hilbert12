import Universal.Continuation

/-! Analytic transport of the radicals, their finite combinations and the full germ. -/

noncomputable section
namespace TorsionFields
open Complex Filter Finset Metric
open scoped Classical Topology

variable {γ : Path (1 : ℂ) 1} {X q : ℂ} {n : ℕ} {D : ℂ → ℤ}

section Algebra

variable {f g f' g' : ℂ → ℂ}

private lemma Continues.const (a : ℂ) : Continues γ (fun _ => a) (fun _ => a) :=
  ⟨fun _ _ => a, .rfl, .rfl, fun _ => analyticAt_const, fun _ => Eventually.of_forall fun _ => .rfl⟩

private lemma Continues.add (h : Continues γ f g) (h' : Continues γ f' g') :
    Continues γ (fun w => f w + f' w) (fun w => g w + g' w) := by
  obtain ⟨a, a₀, a₁, ha, ea⟩ := h
  obtain ⟨b, b₀, b₁, hb, eb⟩ := h'
  exact ⟨fun t w => a t w + b t w, a₀.add b₀, a₁.add b₁, fun t => (ha t).add (hb t),
    fun t => ((ea t).and (eb t)).mono fun _ hs => hs.1.add hs.2⟩

private lemma Continues.mul (h : Continues γ f g) (h' : Continues γ f' g') :
    Continues γ (fun w => f w * f' w) (fun w => g w * g' w) := by
  obtain ⟨a, a₀, a₁, ha, ea⟩ := h
  obtain ⟨b, b₀, b₁, hb, eb⟩ := h'
  exact ⟨fun t w => a t w * b t w, a₀.mul b₀, a₁.mul b₁, fun t => (ha t).mul (hb t),
    fun t => ((ea t).and (eb t)).mono fun _ hs => hs.1.mul hs.2⟩

private lemma Continues.div_const (h : Continues γ f g) (c : ℂ) :
    Continues γ (fun w => f w / c) (fun w => g w / c) := by
  simp only [div_eq_mul_inv]
  exact h.mul (.const _)

private lemma Continues.pow (h : Continues γ f g) (k : ℕ) :
    Continues γ (fun w => f w ^ k) (fun w => g w ^ k) := by
  induction k with
  | zero => simp only [pow_zero]; exact .const _
  | succ k ih => simp only [pow_succ]; exact ih.mul h

private lemma Continues.sum {ι : Type} (s : Finset ι) {a b : ι → ℂ → ℂ}
    (h : ∀ i, Continues γ (a i) (b i)) :
    Continues γ (fun w => ∑ i ∈ s, a i w) (fun w => ∑ i ∈ s, b i w) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact .const _
  | @insert i s hi ih => simp only [sum_insert hi]; exact (h i).add ih

private lemma Continues.prod {ι : Type} (s : Finset ι) {a b : ι → ℂ → ℂ}
    (h : ∀ i, Continues γ (a i) (b i)) :
    Continues γ (fun w => ∏ i ∈ s, a i w) (fun w => ∏ i ∈ s, b i w) := by
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact .const _
  | @insert i s hi ih => simp only [prod_insert hi]; exact (h i).mul ih

end Algebra

/- Two continuous logarithms agreeing at one point agree near that point. -/
private lemma log_agree {α : Type} [TopologicalSpace α] {x : α} {f g : α → ℂ}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) (hx : f x = g x)
    (he : ∀ᶠ y in 𝓝 x, exp (f y) = exp (g y)) : f =ᶠ[𝓝 x] g := by
  have ht : Tendsto (fun y => (f y - g y).im) (𝓝 x) (𝓝 0) := by
    have h := continuous_im.continuousAt.comp (hf.sub hg)
    simpa only [Function.comp_def, Pi.sub_apply, hx, sub_self, zero_im] using h.tendsto
  filter_upwards [ht.eventually (Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos), he]
    with y hy ey
  have h := log_exp hy.1 hy.2.le
  rw [exp_sub, ey, div_self (exp_ne_zero _), log_one] at h
  exact sub_eq_zero.mp h.symm

/-- The increment `L` fixes the sheet at each center; the remaining log is
always taken near 1, including on the two endpoint neighborhoods. -/
private lemma continues_radical {c : ℂ} {a : ℂ → ℂ} {d : ℤ} (m : ℕ)
    (ha : ContinuousAt a 1) (he : ∀ᶠ w in 𝓝 (1 : ℂ), exp (a w) = 1 + w * c)
    (hL : ∃ L : C(unitInterval, ℂ), L 0 = 0 ∧ L 1 = d * (2 * Real.pi * I) ∧
      ∀ t, exp (L t) = (1 + γ t * c) / (1 + c)) :
    Continues γ (fun w => exp (a w / m)) (fun w => turn m d * exp (a w / m)) := by
  obtain ⟨L, h₀, h₁, hL⟩ := hL
  have ha₁ : exp (a 1) = 1 + c := by simpa using he.self_of_nhds
  have hc : 1 + c ≠ 0 := ha₁ ▸ exp_ne_zero _
  have hn (t) : 1 + γ t * c ≠ 0 := by
    intro h
    exact exp_ne_zero (L t) (by rw [hL, h, zero_div])
  let A (t : unitInterval) (w : ℂ) := a 1 + L t + log ((1 + w * c) / (1 + γ t * c))
  have center (t) : A t (γ t) = a 1 + L t := by simp [A, div_self (hn t)]
  have analytic (t) : AnalyticAt ℂ (A t) (γ t) := by
    have H : AnalyticAt ℂ (fun w : ℂ => (1 + w * c) / (1 + γ t * c)) (γ t) :=
      (analyticAt_const.add (analyticAt_id.mul analyticAt_const)).div_const
    exact analyticAt_const.add (H.clog (by rw [div_self (hn t)]; exact one_mem_slitPlane))
  have base (t) : exp (a 1 + L t) = 1 + γ t * c := by
    rw [exp_add, ha₁, hL, mul_div_cancel₀ _ hc]
  have lift (t) : ∀ᶠ w in 𝓝 (γ t), exp (A t w) = 1 + w * c := by
    have h : ContinuousAt (fun w : ℂ => 1 + w * c) (γ t) := by fun_prop
    filter_upwards [h.eventually_ne (hn t)] with w hw
    unfold A
    rw [exp_add, base, exp_log (div_ne_zero hw (hn t)), mul_div_cancel₀ _ (hn t)]
  have local_eq (t) : ∀ᶠ s in 𝓝 t, A s =ᶠ[𝓝 (γ s)] A t := by
    have hγ := γ.continuous.continuousAt (x := t)
    have close : (fun s => A t (γ s)) =ᶠ[𝓝 t] fun s => a 1 + L s :=
      log_agree ((analytic t).continuousAt.comp hγ) (continuousAt_const.add L.continuous.continuousAt)
        (center t) ((hγ.eventually (lift t)).mono fun s hs => hs.trans (base s).symm)
    filter_upwards [close, hγ.eventually (analytic t).eventually_continuousAt,
      hγ.eventually (eventually_eventually_nhds.mpr (lift t))] with s hs hs' hs''
    exact log_agree (analytic s).continuousAt hs' ((center s).trans hs.symm)
      (((lift s).and hs'').mono fun _ hw => hw.1.trans hw.2.symm)
  have start : A 0 =ᶠ[𝓝 1] a := by
    have han := analytic 0
    have hl := lift 0
    have hs := center 0
    rw [γ.source] at han hl hs
    exact log_agree han.continuousAt ha (by simpa [h₀] using hs)
      ((hl.and he).mono fun _ hw => hw.1.trans hw.2.symm)
  refine ⟨fun t w => exp (A t w / m), ?_, ?_, fun t => (analytic t).div_const.cexp, ?_⟩
  · filter_upwards [start] with w hw using congrArg (fun z => exp (z / m)) hw
  · filter_upwards [start] with w hw
    have h : A 1 w = d * (2 * Real.pi * I) + a w := by
      rw [← hw]
      unfold A
      rw [γ.source, γ.target, h₀, h₁]; ring
    rw [h, add_div, exp_add, mul_div_assoc, exp_int_mul]
    rfl
  · exact fun t => (local_eq t).mono fun _ hs => hs.mono fun _ hw =>
      congrArg (fun z => exp (z / m)) hw

private lemma Winds.continuesBit (h : Winds X γ D) :
    Continues γ bit (fun w => turn 2 (D (-2)) * bit w) := by
  let a (w : ℂ) := log (-I * (1 - 2*w)) + I * (Real.pi : ℂ) / 2
  have ha : ContinuousAt a 1 :=
    ((show ContinuousAt (fun w : ℂ => -I * (1 - 2*w)) 1 by fun_prop).clog one_mem_slit.2).add
      continuousAt_const
  have he : ∀ᶠ w in 𝓝 (1 : ℂ), exp (a w) = 1 + w * (-2) := by
    filter_upwards [isOpen_slit.mem_nhds one_mem_slit] with w hw
    unfold a
    rw [exp_add, exp_log (slitPlane_ne_zero hw.2),
      show I * (Real.pi : ℂ) / 2 = log I by rw [log_I]; ring, exp_log I_ne_zero]
    rw [mul_right_comm, neg_mul, I_mul_I]; ring
  have hr := continues_radical (γ := γ) (d := D (-2)) 2 ha he (h none)
  rw [Nat.cast_ofNat] at hr
  exact hr

private lemma Winds.continuesRoot (h : Winds X γ D) (hx : ‖X‖ < 1)
    {k : ℕ} (p : Block k) (v : (ZMod p.m)ˣ) :
    Continues γ (fun w => p.root X w v) (fun w => p.twist X D v * p.root X w v) := by
  have ha : ContinuousAt (fun w => log (1 + w * p.arg X v)) 1 :=
    (show ContinuousAt (fun w => 1 + w * p.arg X v) 1 by fun_prop).clog
      (arg_mem_slitPlane p hx one_mem_slit.1 v)
  refine continues_radical (c := p.arg X v) (d := D (p.arg X v)) p.m ha ?_ (h (some ⟨k,p,v⟩))
  filter_upwards [isOpen_slit.mem_nhds one_mem_slit] with w hw
  exact exp_log (slitPlane_ne_zero (arg_mem_slitPlane p hx hw.1 v))

private lemma Winds.continuesB (h : Winds X γ D) (hx : ‖X‖ < 1) (k : ℕ) :
    Continues γ (B k X) (fun w => rolledB k X w D) := by
  unfold B rolledB Block.C Block.moved Block.R Hilbert12.Circular.R
  refine Continues.mul ((Continues.const 1).add h.continuesBit) ?_
  refine Continues.pow (Continues.div_const (Continues.sum univ fun p => ?_) _) k
  refine Continues.div_const (Continues.sum univ fun a => ?_) _
  exact Continues.prod univ fun v => (h.continuesRoot hx p v).pow (a * v⁻¹.val).val

private def prefixGerm (n : ℕ) (X q w : ℂ) : ℂ :=
  2 + q + ∑ k : Levels n, (d k.val : ℂ) * W q k.val * B k.val X w

private lemma Winds.continuesPrefix (h : Winds X γ D) (hx : ‖X‖ < 1) (n : ℕ) (q : ℂ) :
    Continues γ (prefixGerm n X q) (rolled n X q D) := by
  unfold prefixGerm rolled
  refine (Continues.const _).add (Continues.sum univ fun k => ?_)
  exact (Continues.const _).mul (h.continuesB hx k.val)

private lemma prefixGerm_eq (n : ℕ) (X q w : ℂ) :
    prefixGerm n X q w = 2 + q + ∑ k ∈ Icc 2 n, term k X q w := by
  symm
  rw [prefixGerm, ← sum_coe_sort]
  exact congrArg (2 + q + ·) (sum_congr rfl fun k _ => ite_eq_left (mem_Icc.mp k.property).1)

/-- At a torsion argument the germ itself truncates, so transport has the
prescribed finite endpoint without any manipulation of infinite sums. -/
theorem Winds.continues (h : Winds X γ D) (hx : ‖X‖ < 1) (hn : 0 < n) (hq : q ^ n = 1) :
    Continues γ (germ X q) (rolled n X q D) := by
  have he : germ X q = prefixGerm n X q := by
    funext w
    rw [prefixGerm_eq, germ, tsum_eq_sum (s := Icc 2 n)]
    intro k hk
    by_cases h₂ : 2 ≤ k
    · have hnk : n < k := lt_of_not_ge fun h' => hk (mem_Icc.mpr ⟨h₂, h'⟩)
      rw [term, ite_eq_left h₂, W_vanish hn hq hnk, mul_zero, zero_mul]
    · exact ite_eq_right h₂
  rw [he]
  exact h.continuesPrefix hx n q

section Tail

variable {k : ℕ} {w : ℂ}

/- The common bit is factored out before estimating the high levels. -/
private def bareTerm (k : ℕ) (X q w : ℂ) : ℂ :=
  (d k : ℂ) * W q k * ((∑ p : Block k, p.C X w) / (Fintype.card (Block k) : ℂ)) ^ k

private def bareTail (n : ℕ) (X q w : ℂ) : ℂ := ∑' j, bareTerm (j + (n + 1)) X q w

private lemma safe_arg (p : Block k) (v : (ZMod p.m)ˣ) (hx : ‖X‖ < 1) (hw : ‖w‖ < k) :
    ‖w * p.arg X v‖ ≤ 1 / (k : ℝ)^2 ∧ 1 + w * p.arg X v ∈ slitPlane := by
  have hk : (2 : ℝ) ≤ k := by exact_mod_cast p.lo.trans p.hi
  have hk' : (0 : ℝ) < k := by linarith
  have h : ‖w * p.arg X v‖ ≤ 1 / (k : ℝ)^2 := by
    rw [norm_mul]
    refine (mul_le_mul hw.le (norm_arg p hx v) (norm_nonneg _) hk'.le).trans ?_
    field_simp
    norm_num
  exact ⟨h, mem_slitPlane_of_norm_lt_one (h.trans_lt (div_lt_self zero_lt_one (by nlinarith)))⟩

private lemma norm_radical_power (p : Block k) (v : (ZMod p.m)ˣ) (a : ZMod p.m)
    (hx : ‖X‖ < 1) (hw : ‖w‖ < k) :
    ‖p.root X w v ^ a.val‖ ≤ Real.exp (1 / (k : ℝ)^2) := by
  obtain ⟨harg, hs⟩ := safe_arg p v hx hw
  have hp : p.root X w v ^ p.m = 1 + w * p.arg X v := by
    rw [Block.root, ← Complex.exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne p.m)),
      exp_log (slitPlane_ne_zero hs)]
  rw [norm_pow]
  rcases le_total ‖p.root X w v‖ 1 with h | h
  · exact (pow_le_one₀ (norm_nonneg _) h).trans (Real.one_le_exp (by positivity))
  calc
    _ ≤ ‖p.root X w v‖ ^ p.m := pow_le_pow_right₀ h (ZMod.val_lt a).le
    _ = ‖1 + w * p.arg X v‖ := by rw [← norm_pow, hp]
    _ ≤ ‖(1 : ℂ)‖ + ‖w * p.arg X v‖ := norm_add_le _ _
    _ ≤ _ := by rw [norm_one]; linarith [Real.add_one_le_exp (1 / (k : ℝ)^2)]

private lemma norm_average {ι : Type} [Fintype ι] {f : ι → ℂ} {M : ℝ}
    (hc : 0 < Fintype.card ι) (h : ∀ i, ‖f i‖ ≤ M) :
    ‖(∑ i, f i) / (Fintype.card ι : ℂ)‖ ≤ M := by
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity), mul_comm]
  simpa using norm_sum_le_of_le univ (fun i _ => h i)

private lemma norm_C_large (p : Block k) (hx : ‖X‖ < 1) (hw : ‖w‖ < k) :
    ‖p.C X w‖ ≤ Real.exp (1 / (k : ℝ)^2) ^ k := by
  have hc : 0 < Fintype.card (ZMod p.m) := by rw [ZMod.card]; exact NeZero.pos _
  have hr (a : ZMod p.m) : ‖p.R X w a‖ ≤ Real.exp (1 / (k : ℝ)^2) ^ k := by
    rw [Block.R, Hilbert12.Circular.R, norm_prod]
    calc
      _ ≤ ∏ _v : (ZMod p.m)ˣ, Real.exp (1 / (k : ℝ)^2) :=
        prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun v _ => norm_radical_power p v _ hx hw)
      _ ≤ _ := by
        rw [prod_const, card_univ, ZMod.card_units_eq_totient]
        exact pow_le_pow_right₀ (Real.one_le_exp (by positivity)) ((Nat.totient_le _).trans p.hi)
  simpa only [Block.C, ZMod.card] using norm_average hc hr

/- At zero every circular factor is 1, so the original summable series at
zero already supplies a summable majorant for the coefficients. -/
private lemma coefficient_bound (hk : 2 ≤ k) :
    ‖(d k : ℂ) * W q k‖ ≤ ‖term k X q 0‖ := by
  have hc (p : Block k) : p.C X 0 = 1 := by
    have hm : (p.m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p.m)
    simp [Block.C, Block.R, Hilbert12.Circular.R, Block.root, ZMod.card, hm]
  have hn : (Fintype.card (Block k) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos hk).ne'
  rw [term, ite_eq_left hk, B, bit_zero]
  simp only [hc, sum_const, card_univ, nsmul_eq_mul, mul_one, div_self hn, one_pow, one_add_one_eq_two]
  rw [norm_mul _ (2 : ℂ), Complex.norm_ofNat]
  exact le_mul_of_one_le_right (norm_nonneg _) (by norm_num)

private lemma bareTerm_spec (hk : 2 ≤ k) (hx : ‖X‖ < 1) (hw : ‖w‖ < k) (q : ℂ) :
    AnalyticAt ℂ (bareTerm k X q) w ∧ ‖bareTerm k X q w‖ ≤ ‖term k X q 0‖ * Real.exp 1 := by
  constructor
  · unfold bareTerm Block.C Block.R Hilbert12.Circular.R
    refine analyticAt_const.mul (AnalyticAt.pow (AnalyticAt.div_const ?_) _)
    refine univ.analyticAt_fun_sum fun p _ => AnalyticAt.div_const ?_
    refine univ.analyticAt_fun_sum fun a _ => univ.analyticAt_fun_prod fun v _ => ?_
    have h : AnalyticAt ℂ (fun z => 1 + z * p.arg X v) w :=
      analyticAt_const.add (analyticAt_id.mul analyticAt_const)
    exact ((h.clog (safe_arg p v hx hw).2).div_const.cexp).pow _
  · have he : (Real.exp (1 / (k : ℝ)^2) ^ k) ^ k = Real.exp 1 := by
      rw [← pow_mul, ← Real.exp_nat_mul, Nat.cast_mul, ← sq, mul_div_cancel₀ _ (by positivity)]
    rw [bareTerm, norm_mul, norm_pow]
    exact mul_le_mul (coefficient_bound hk)
      ((pow_le_pow_left₀ (norm_nonneg _) (norm_average (card_pos hk) (fun p => norm_C_large p hx hw)) k).trans_eq he)
      (by positivity) (norm_nonneg _)

private lemma bareTail_analytic (hn : 2 ≤ n) (hx : ‖X‖ < 1) (hq : q ≠ 0) (hw : ‖w‖ < n) :
    AnalyticAt ℂ (bareTail n X q) w := by
  have ho : IsOpen {z : ℂ | ‖z‖ < n} := isOpen_lt continuous_norm continuous_const
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hw)
  have hu : Summable (fun j => ‖term (j + (n + 1)) X q 0‖ * Real.exp 1) :=
    ((summable_nat_add_iff (n + 1)).mpr (summable_term hx hq zero_mem_slit).norm).mul_right _
  have hs (j : ℕ) (z : ℂ) (hz : z ∈ ball w r) :=
    bareTerm_spec (show 2 ≤ j + (n + 1) by omega) hx
      (lt_of_lt_of_le (show ‖z‖ < n from hsub hz) (by exact_mod_cast (show n ≤ j + (n + 1) by omega))) q
  exact analyticAt_tsum_of_ball_bound (g := fun j => bareTerm (j + (n + 1)) X q)
    hr hu (fun j z hz => (hs j z hz).1) (fun j z hz => (hs j z hz).2)

private lemma germ_split (hn : 2 ≤ n) (hx : ‖X‖ < 1) (hq : q ≠ 0) :
    germ X q =ᶠ[𝓝 1] fun w => prefixGerm n X q w + (1 + bit w) * bareTail n X q w := by
  filter_upwards [isOpen_slit.mem_nhds one_mem_slit] with w hw
  rw [germ, ← (summable_term hx hq hw).sum_add_tsum_nat_add (n + 1), ← add_assoc,
    prefixGerm_eq, bareTail, ← tsum_mul_left]
  have hs : ∑ k ∈ Icc 2 n, term k X q w = ∑ k ∈ range (n + 1), term k X q w := by
    refine sum_subset (fun k hk => mem_range.mpr (Nat.lt_succ_iff.mpr (mem_Icc.mp hk).2)) ?_
    intro k hk he
    exact ite_eq_right (fun h => he (mem_Icc.mpr ⟨h, Nat.le_of_lt_succ (mem_range.mp hk)⟩))
  rw [hs]
  refine congrArg (_ + ·) (tsum_congr fun j => ?_)
  rw [term, ite_eq_left (show 2 ≤ j + (n + 1) by omega), B, bareTerm]
  ring

end Tail

private lemma winds_of_avoids (hγ : ∀ (i : Label) (t : unitInterval), 1 + γ t * slope X i ≠ 0) :
    ∃ D, Winds X γ D := by
  have lift (c : ℂ) (hc : ∀ t, 1 + γ t * c ≠ 0) :
      ∃ (d : ℤ) (L : C(unitInterval, ℂ)), L 0 = 0 ∧ L 1 = d * (2 * Real.pi * I) ∧
        ∀ t, exp (L t) = (1 + γ t * c) / (1 + c) := by
    have hn : 1 + c ≠ 0 := by simpa using hc 0
    let b : C(unitInterval, {z : ℂ // z ≠ 0}) :=
      ⟨fun t => ⟨(1 + γ t * c) / (1 + c), div_ne_zero (hc t) hn⟩, by fun_prop⟩
    obtain ⟨L, hL, h₀⟩ := isCoveringMap_exp.exists_path_lifts b 0
      (Subtype.ext (by simp [b, div_self hn]))
    have H (t) : exp (L t) = (1 + γ t * c) / (1 + c) :=
      congrArg Subtype.val (congrFun hL t)
    have h₁ : exp (L 1) = 1 := by simpa [div_self hn] using H 1
    obtain ⟨d, hd⟩ := exp_eq_one_iff.mp h₁
    exact ⟨d, L, h₀, hd, H⟩
  choose! D hD using lift
  exact ⟨D, fun i => hD _ (hγ i)⟩

/-- Every loop avoiding the branch points admits analytic continuation for
arbitrary nonzero `q`. Only the bit and finitely many levels need transport:
the remaining series converges normally on a ball containing the loop. -/
theorem germ_continues (hx : ‖X‖ < 1) (hq : q ≠ 0)
    (hγ : ∀ (i : Label) (t : unitInterval), 1 + γ t * slope X i ≠ 0) :
    ∃ g, Continues γ (germ X q) g := by
  obtain ⟨D, h⟩ := winds_of_avoids hγ
  obtain ⟨R, hR⟩ := isCompact_univ.exists_bound_of_continuousOn γ.continuous.continuousOn
  obtain ⟨n, hn⟩ := exists_nat_gt (max R 2)
  have hn' : 2 ≤ n := by exact_mod_cast (le_max_right R 2).trans hn.le
  have ht : Continues γ (bareTail n X q) (bareTail n X q) :=
    ⟨fun _ => bareTail n X q, .rfl, .rfl, fun t => bareTail_analytic hn' hx hq
      (lt_of_le_of_lt ((hR t (Set.mem_univ _)).trans (le_max_left R 2)) hn),
      fun _ => Eventually.of_forall fun _ => .rfl⟩
  obtain ⟨A, h₀, h₁, ha, hl⟩ := (h.continuesPrefix hx n q).add
    (((Continues.const 1).add h.continuesBit).mul ht)
  exact ⟨_, A, h₀.trans (germ_split hn' hx hq).symm, h₁, ha, hl⟩

end TorsionFields
