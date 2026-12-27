import Research.Packet
import Universal.HolomorphicBounds
import Universal.HolomorphicSeries

noncomputable section
namespace TorsionFields.RayWave
open scoped Classical Packet
open Finset Complex Metric

private lemma sum_bound {α : Type*} (s : Finset α) {f : α → ℂ} {M : ℝ}
    (h : ∀ a ∈ s, ‖f a‖ ≤ M) : ‖∑ a ∈ s, f a‖ ≤ s.card * M := by
  simpa using norm_sum_le_of_le (f := f) (n := fun _ => M) s h

namespace Code

/-- Centering the frequencies does not change the congruence test at integers. -/
theorem kernel_hit (d : ℕ) (hd : 0 < d) (n r : ℕ) :
    kernel d ((n : ℂ) - r) = if n ≡ r [MOD d] then 1 else 0 := by
  have hp : IsPrimitiveRoot (principal d) d := isPrimitiveRoot_exp d hd.ne'
  let z := principal d ^ n / principal d ^ r
  have he : z = 1 ↔ n ≡ r [MOD d] := by
    unfold z
    rw [div_eq_one_iff_eq (pow_ne_zero _ (hp.ne_zero hd.ne')),
      pow_eq_pow_mod n hp.pow_eq_one, pow_eq_pow_mod r hp.pow_eq_one]
    exact ⟨hp.pow_inj (Nat.mod_lt n hd) (Nat.mod_lt r hd), congrArg (principal d ^ ·)⟩
  have hz : z = exp (2 * Real.pi * I / d * ((n : ℂ) - r)) := by
    unfold z principal Hilbert12.TorsionSeparation.principal
    rw [← exp_nat_mul, ← exp_nat_mul, ← exp_sub]
    congr 1
    ring
  have hk : kernel d ((n : ℂ) - r) = (∑ j ∈ range d, z ^ j) / z ^ (d / 2) / d := by
    unfold kernel
    congr 1
    rw [Finset.sum_div]
    refine sum_congr rfl fun j _ => ?_
    rw [hz, ← exp_nat_mul, ← exp_nat_mul, ← exp_sub]
    congr 1
    ring
  rw [hk]
  split
  · rename_i h
    simp [he.mpr h, hd.ne']
  · rename_i h
    have hz' : z ^ d = 1 := by
      unfold z
      rw [div_pow, pow_right_comm _ n, pow_right_comm _ r,
        hp.pow_eq_one, one_pow, one_pow, div_one]
    rw [geom_sum_eq (he.not.mpr h), hz', sub_self, zero_div, zero_div, zero_div]

private lemma frequency_bound {d j : ℕ} (hd : 0 < d) (hj : j < d) :
    |2 * ((j : ℝ) - ↑(d / 2 : ℕ)) / d| ≤ 1 := by
  have hd' : 0 < (d : ℝ) := by positivity
  have ha : 2 * (↑(d / 2 : ℕ) : ℝ) ≤ d := by exact_mod_cast (show 2 * (d / 2) ≤ d by omega)
  have hb : 2 * (j : ℝ) ≤ d + 2 * (↑(d / 2 : ℕ) : ℝ) := by
    exact_mod_cast (show 2 * j ≤ d + 2 * (d / 2) by omega)
  rw [abs_div, abs_of_pos hd', div_le_iff₀ hd', one_mul, abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) j]

/-- The exponential type is bounded independently of the modulus. -/
theorem kernel_bound (d : ℕ) (hd : 0 < d) (t : ℂ) :
    ‖kernel d t‖ ≤ Real.exp (Real.pi * |t.im|) := by
  rw [kernel, norm_div, norm_natCast, div_le_iff₀ (by positivity)]
  refine (sum_bound _ (M := Real.exp (Real.pi * |t.im|)) ?_).trans_eq ?_
  · intro j hj
    let w := 2 * ((j : ℝ) - ↑(d / 2 : ℕ)) / d
    have hw : |w| ≤ 1 := frequency_bound hd (mem_range.mp hj)
    have he : 2 * Real.pi * I * ((j : ℂ) - ↑(d / 2 : ℕ)) / d * t =
        ↑(Real.pi * w) * (I * t) := by unfold w; push_cast; ring
    rw [norm_exp, Real.exp_le_exp, he, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, I_mul_re]
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_neg, abs_mul, abs_of_pos Real.pi_pos]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right Real.pi_pos.le hw) (abs_nonneg _)
  · rw [card_range, mul_comm]

end Code

private lemma analytic_R {k : ℕ} (p : Block k) (a : ZMod p.m) {X : ℂ} (hx : ‖X‖ < 1) :
    AnalyticAt ℂ (fun x => p.R x 1 a) X := by
  unfold Block.R Hilbert12.Circular.R
  refine univ.analyticAt_fun_prod fun v _ => ?_
  apply AnalyticAt.pow
  have h : AnalyticAt ℂ (fun x => p.arg x v) X := by
    unfold Block.arg Block.eval
    apply AnalyticAt.div_const
    refine univ.analyticAt_fun_sum fun i _ => univ.analyticAt_fun_sum fun j _ => ?_
    exact (analyticAt_const.mul (analyticAt_id.pow i.val)).mul analyticAt_const
  have ha : AnalyticAt ℂ (fun x => 1 + 1 * p.arg x v) X :=
    analyticAt_const.add (analyticAt_const.mul h)
  exact (ha.clog (arg_mem_slitPlane p hx (by norm_num) v)).div_const.cexp

private lemma analytic_weight {k : ℕ} (u : Word k) {X : ℂ} (hx : ‖X‖ < 1) :
    AnalyticAt ℂ (fun x => weight x u) X := by
  unfold weight
  refine analyticAt_const.mul (univ.analyticAt_fun_prod fun j _ => ?_)
  exact (analytic_R _ _ hx).div_const.div_const

lemma Packet.value_one_ne_zero (P : Packet) {X : ℂ} (hx : ‖X‖ < 1) : P.value X 1 ≠ 0 := by
  have hp : 0 < l (P.value X 1) := by
    simp only [Packet.value, Subgroup.coe_one, Units.val_one, one_pow, mul_one, l, re_sum,
      im_sum, ← sum_add_distrib]
    exact sum_pos (fun a _ => weight_pos P.hk hx (P.twist a)) univ_nonempty
  intro he
  simp [he, l] at hp

theorem Packet.value_bound (P : Packet) {X : ℂ} (hx : ‖X‖ < 1) (a : P.Tag) :
    ‖P.value X a‖ ≤ P.width * (3 : ℝ) := by
  have ha : ‖a.val.val‖ = 1 := norm_eq_one_of_pow_eq_one
    ((mem_rootsOfUnity' _ _).mp a.property) (NeZero.ne _)
  have hc : (Fintype.card (ZMod P.width)ˣ : ℝ) ≤ P.width := by
    rw [ZMod.card_units_eq_totient]
    exact_mod_cast Nat.totient_le _
  unfold Packet.value
  refine le_trans (sum_bound _ (M := 3) ?_) ?_
  · intro b _
    rw [norm_mul, norm_pow, ha, one_pow, mul_one]
    exact (single_le_sum (f := fun u => ‖weight X u‖) (fun _ _ => norm_nonneg _)
      (mem_univ (P.twist b))).trans (weight_sum P.hk hx)
  · rw [card_univ]
    exact mul_le_mul_of_nonneg_right hc (by norm_num)

namespace Code
variable (C : Code)

theorem term_analytic (i : ℕ) :
    AnalyticOnNhd ℂ (fun z : ℂ × ℂ => C.term i z.1 z.2) {z | ‖z.1‖ < 1} := by
  intro z hz
  change ‖z.1‖ < 1 at hz
  unfold term
  refine analyticAt_const.mul (univ.analyticAt_fun_sum fun a _ => AnalyticAt.mul ?_ ?_)
  · unfold kernel
    apply AnalyticAt.div_const
    refine (range _).analyticAt_fun_sum fun j _ => ?_
    exact (analyticAt_const.mul (analyticAt_snd.sub analyticAt_const)).cexp
  · unfold Packet.value
    refine univ.analyticAt_fun_sum fun b _ => ?_
    exact ((analytic_weight _ hz).comp analyticAt_fst).mul analyticAt_const

theorem term_bound (i : ℕ) {X : ℂ} (hx : ‖X‖ < 1) (t : ℂ) :
    ‖C.term i X t‖ ≤ 3 * Real.exp (Real.pi * |t.im|) * (1 / 2) ^ (i + 1) := by
  let P := C.packet i
  have hw : (0 : ℝ) < P.width := by exact_mod_cast NeZero.pos P.width
  have hc : Fintype.card P.Tag = P.width := by
    rw [← Nat.card_eq_fintype_card]
    exact (principal_primitive _).card_rootsOfUnity
  have hs : ‖(scale i P : ℂ)‖ = 1 / ((2 : ℝ) ^ (i + 1) * (P.width : ℝ) ^ 2) := by
    rw [norm_ratCast, scale]
    push_cast
    exact abs_of_pos (by positivity)
  rw [term, norm_mul]
  calc
    _ ≤ ‖(scale i P : ℂ)‖ * ((univ : Finset P.Tag).card *
        (Real.exp (Real.pi * |t.im|) * (P.width * (3 : ℝ)))) := by
      refine mul_le_mul_of_nonneg_left (sum_bound _ fun a _ => ?_) (norm_nonneg _)
      rw [norm_mul]
      have hk := kernel_bound (C.prime i ^ 2) (pow_pos (C.isPrime i).pos _) (t - C.residue i a)
      rw [sub_im, natCast_im, sub_zero] at hk
      exact mul_le_mul hk (P.value_bound hx a) (norm_nonneg _) (Real.exp_pos _).le
    _ = _ := by rw [hs, card_univ, hc, div_pow, one_pow]; field_simp

private lemma majorant_sum (R : ℝ) (N : ℕ) :
    HasSum (fun i : ℕ => 3 * Real.exp (Real.pi * R) * (1 / 2) ^ (i + N + 1))
      (3 * Real.exp (Real.pi * R) * (1 / 2) ^ N) := by
  have h := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_left
    (3 * Real.exp (Real.pi * R) * (1 / 2) ^ (N + 1))
  convert! h using 1
  · funext i
    rw [add_assoc, pow_add]
    ring
  · rw [pow_succ]
    ring

theorem summable_term {X : ℂ} (hx : ‖X‖ < 1) (t : ℂ) : Summable (fun i => C.term i X t) :=
  .of_norm_bounded (majorant_sum |t.im| 0).summable (fun i => C.term_bound i hx t)

theorem wave_tail_bound {X : ℂ} (hx : ‖X‖ < 1) (t : ℂ) (N : ℕ) :
    ‖C.wave X t - ∑ i ∈ range N, C.term i X t‖ ≤
      3 * Real.exp (Real.pi * |t.im|) * (1 / 2) ^ N := by
  rw [wave, ← (C.summable_term hx t).sum_add_tsum_nat_add N, add_sub_cancel_left]
  have hm := majorant_sum |t.im| N
  have hb := fun i => C.term_bound (i + N) hx t
  have hs := hm.summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb
  exact (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum hb hm.summable).trans_eq hm.tsum_eq)

theorem wave_bound {X : ℂ} (hx : ‖X‖ < 1) (t : ℂ) :
    ‖C.wave X t‖ ≤ 3 * Real.exp (Real.pi * |t.im|) := by
  simpa using C.wave_tail_bound hx t 0

private lemma strip_bound (R : ℝ) (i : ℕ) (z : ℂ × ℂ) (hx : ‖z.1‖ < 1) (ht : |z.2.im| ≤ R) :
    ‖C.term i z.1 z.2‖ ≤ 3 * Real.exp (Real.pi * R) * (1 / 2) ^ (i + 1) := by
  refine (C.term_bound i hx z.2).trans ?_
  gcongr

/-- Uniform convergence on every horizontal strip, even up to the open disk's boundary. -/
theorem wave_uniform (R : ℝ) :
    HasSumUniformlyOn (fun i (z : ℂ × ℂ) => C.term i z.1 z.2) (fun z => C.wave z.1 z.2)
      {z | ‖z.1‖ < 1 ∧ |z.2.im| ≤ R} :=
  .of_norm_le_summable (majorant_sum R 0).summable fun i z hz => C.strip_bound R i z hz.1 hz.2

theorem wave_analytic :
    AnalyticOnNhd ℂ (fun z : ℂ × ℂ => C.wave z.1 z.2) {z | ‖z.1‖ < 1} := by
  intro z hz
  let R := |z.2.im| + 1
  have ho : IsOpen {w : ℂ × ℂ | ‖w.1‖ < 1 ∧ |w.2.im| < R} :=
    (isOpen_lt continuous_fst.norm continuous_const).inter
      (isOpen_lt (continuous_im.comp continuous_snd).abs continuous_const)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds (x := z) ⟨hz, lt_add_one _⟩)
  unfold wave
  refine analyticAt_tsum_of_ball_bound (x := z) (g := fun i (w : ℂ × ℂ) => C.term i w.1 w.2)
    hr (majorant_sum R 0).summable ?_ ?_
  · intro i w hw
    exact C.term_analytic i w (hsub hw).1
  · intro i w hw
    exact C.strip_bound R i w (hsub hw).1 (hsub hw).2.le

end Code
end TorsionFields.RayWave
