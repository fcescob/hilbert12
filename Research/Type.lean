import Research.Samples
import Research.Analytic

/-! Sharp exponential type of the centered wave. Integer translates isolate a
single nonconstant Fourier mode of a finite prefix: the CRT makes every other
packet constant on the chosen progression. The strip tail bound then removes
the truncation, without requiring any relation between its length and height. -/
noncomputable section
namespace TorsionFields.RayWave
open scoped Classical Packet Topology
open Finset Complex

namespace Code

/-- The factor on translating the centered mode by one. -/
def modeRoot (d j : ℕ) : ℂ := principal d ^ j / principal d ^ (d / 2)

/-- The real exponential rate in the positive imaginary direction. -/
def modeRate (d j : ℕ) : ℝ := Real.pi * (2 * (↑(d / 2 : ℕ) - (j : ℝ))) / d

def tone (d j : ℕ) (t : ℂ) : ℂ :=
  exp (2 * Real.pi * I * ((j : ℂ) - ↑(d / 2 : ℕ)) / d * t)

lemma norm_tone (d j : ℕ) (t : ℂ) : ‖tone d j t‖ = Real.exp (modeRate d j * t.im) := by
  have he : 2 * Real.pi * I * ((j : ℂ) - ↑(d / 2 : ℕ)) / d * t =
      ↑(-modeRate d j) * (I * t) := by unfold modeRate; push_cast; ring
  rw [tone, norm_exp, he, re_ofReal_mul, I_mul_re, neg_mul_neg]

private lemma tone_nat (d j n : ℕ) : tone d j n = modeRoot d j ^ n := by
  unfold tone modeRoot principal Hilbert12.TorsionSeparation.principal
  rw [div_pow, ← exp_nat_mul, ← exp_nat_mul, ← exp_nat_mul, ← exp_nat_mul, ← exp_sub]
  congr 1
  ring

private lemma tone_add_nat (d j : ℕ) (t : ℂ) (n : ℕ) :
    tone d j (t + n) = tone d j t * modeRoot d j ^ n := by
  rw [← tone_nat, tone, tone, tone, mul_add, exp_add]

private lemma tone_sub_nat (d j : ℕ) (t : ℂ) (n : ℕ) :
    tone d j (t - n) = tone d j t / modeRoot d j ^ n := by
  rw [← tone_nat, tone, tone, tone, mul_sub, exp_sub]

private lemma modeRoot_pow (d j : ℕ) [NeZero d] : modeRoot d j ^ d = 1 := by
  rw [modeRoot, div_pow, pow_right_comm _ j, pow_right_comm _ (d / 2),
    (principal_primitive d).pow_eq_one, one_pow, one_pow, div_one]

private lemma modeRoot_inj {d j k : ℕ} [NeZero d] (hj : j < d) (hk : k < d) :
    modeRoot d j = modeRoot d k ↔ j = k := by
  have hp := principal_primitive d
  rw [modeRoot, modeRoot, div_left_inj' (pow_ne_zero _ (hp.ne_zero (NeZero.ne _)))]
  exact ⟨hp.pow_inj hj hk, congrArg (principal d ^ ·)⟩

private lemma pow_of_modEq {z : ℂ} {d r s : ℕ} (hz : z ^ d = 1) (h : r ≡ s [MOD d]) :
    z ^ r = z ^ s := by
  rw [pow_eq_pow_mod r hz, pow_eq_pow_mod s hz]
  exact congrArg (z ^ ·) h

variable (C : Code)

/-- Fourier coefficient at numerator `j - ⌊p²/2⌋`, including the packet's scale. -/
def spectrum (i : ℕ) (X : ℂ) (j : ℕ) : ℂ :=
  (scale i (C.packet i) : ℂ) / ↑(C.prime i ^ 2 : ℕ) *
    ∑ a : (C.packet i).Tag, (C.packet i).value X a / modeRoot (C.prime i ^ 2) j ^ C.residue i a

theorem term_spectrum (i : ℕ) (X t : ℂ) : C.term i X t =
    ∑ j ∈ range (C.prime i ^ 2), C.spectrum i X j * tone (C.prime i ^ 2) j t := by
  unfold term kernel spectrum
  simp_rw [Finset.sum_div, sum_mul, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun a _ => ?_
  change _ * (tone (C.prime i ^ 2) j (t - C.residue i a) / _ * _) = _
  rw [tone_sub_nat]
  ring

/-- All shifts are multiples of `p`, so coefficients repeat every `p` indices. -/
lemma spectrum_mod (i : ℕ) (X : ℂ) (j : ℕ) :
    C.spectrum i X (j % C.prime i) = C.spectrum i X j := by
  unfold spectrum
  refine congrArg (_ * ·) (sum_congr rfl fun a _ => ?_)
  congr 1
  rw [modeRoot, modeRoot, div_pow, div_pow, ← pow_mul, ← pow_mul (principal _) j]
  refine congrArg (· / _) (pow_of_modEq (principal_primitive _).pow_eq_one ?_)
  rw [residue, ← mul_assoc, ← mul_assoc, sq]
  exact ((Nat.mod_modEq j (C.prime i)).mul_right' _).mul_right _

private lemma term_residue_ne_zero (i : ℕ) {X : ℂ} (hx : ‖X‖ < 1) :
    C.term i X (C.residue i 1) ≠ 0 := by
  have he (a : (C.packet i).Tag) :
      kernel (C.prime i ^ 2) ((C.residue i 1 : ℂ) - C.residue i a) =
        if a = 1 then 1 else 0 := by
    rw [kernel_hit _ (pow_pos (C.isPrime i).pos _)]
    refine if_congr ⟨fun h => ?_, fun h => by rw [h]⟩ rfl rfl
    apply C.faithful i
    apply Units.ext
    have e := (C.hit_at_multiple i (C.encode i 1).val.val a).mp h
    rwa [ZMod.natCast_zmod_val, eq_comm] at e
  have hs : (scale i (C.packet i) : ℂ) ≠ 0 := by exact_mod_cast (scale_pos i _).ne'
  rw [term]
  simp_rw [he]
  simpa using mul_ne_zero hs ((C.packet i).value_one_ne_zero hx)

/-- Every packet has a nonzero coefficient among the first `p` modes. -/
theorem exists_spectrum_ne_zero (i : ℕ) {X : ℂ} (hx : ‖X‖ < 1) :
    ∃ j < C.prime i, C.spectrum i X j ≠ 0 := by
  have ht := C.term_residue_ne_zero i hx
  rw [C.term_spectrum] at ht
  obtain ⟨j, _, hj⟩ := exists_ne_zero_of_sum_ne_zero ht
  refine ⟨j % C.prime i, Nat.mod_lt _ (C.isPrime i).pos, ?_⟩
  rw [C.spectrum_mod]
  exact left_ne_zero_of_mul hj

private lemma orthogonality {d : ℕ} [NeZero d] {z w : ℂ} (hz : z ^ d = 1) (hw : w ^ d = 1) :
    ∑ n ∈ range d, (z / w) ^ n = if z = w then (d : ℂ) else 0 := by
  have hw' : w ≠ 0 := by
    rintro rfl
    simp [NeZero.ne d] at hw
  split
  · rename_i h
    simp [h, div_self hw']
  · rename_i h
    rw [geom_sum_eq ((div_eq_one_iff_eq hw').not.mpr h), div_pow, hz, hw, div_one,
      sub_self, zero_div]

private lemma shift_sum (k : ℕ) (X t w : ℂ) (d r : ℕ) :
    ∑ n ∈ range d, C.term k X (t + ↑(r * n : ℕ)) / w ^ n =
      ∑ b ∈ range (C.prime k ^ 2), C.spectrum k X b * tone (C.prime k ^ 2) b t *
        ∑ n ∈ range d, (modeRoot (C.prime k ^ 2) b ^ r / w) ^ n := by
  simp_rw [C.term_spectrum, Finset.sum_div, tone_add_nat, pow_mul]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [div_pow]
  ring

/-- A single progression isolates the chosen nonconstant mode for every
complex base point. The progression has only `p²` samples regardless of the
other packet sizes. -/
theorem isolate_mode {S : Finset ℕ} {i j : ℕ} (hi : i ∈ S)
    (hj : j < C.prime i ^ 2) (hn : j ≠ C.prime i ^ 2 / 2) :
    ∃ r : ℕ, ∀ X t : ℂ,
      (∑ n ∈ range (C.prime i ^ 2),
        (∑ k ∈ S, C.term k X (t + ↑(r * n : ℕ))) / modeRoot (C.prime i ^ 2) j ^ n) =
      ↑(C.prime i ^ 2 : ℕ) * (C.spectrum i X j * tone (C.prime i ^ 2) j t) := by
  obtain ⟨r, hr⟩ := Nat.chineseRemainderOfFinset (fun k => if k = i then 1 else 0)
    (fun k => C.prime k ^ 2) S (fun k _ => pow_ne_zero _ (C.isPrime k).ne_zero)
    (fun k _ l _ h => Nat.Coprime.pow _ _
      ((Nat.coprime_primes (C.isPrime k) (C.isPrime l)).mpr (C.distinct.ne h)))
  have hpow (k : ℕ) (hk : k ∈ S) (b : ℕ) :
      modeRoot (C.prime k ^ 2) b ^ r =
        modeRoot (C.prime k ^ 2) b ^ (if k = i then 1 else 0 : ℕ) :=
    pow_of_modEq (modeRoot_pow _ _) (hr k hk)
  have hw := modeRoot_pow (C.prime i ^ 2) j
  have hne : 1 ≠ modeRoot (C.prime i ^ 2) j := by
    have hp := principal_primitive (C.prime i ^ 2)
    intro he
    apply hn
    exact hp.pow_inj hj (Nat.div_lt_self (NeZero.pos _) (by decide))
      ((div_eq_one_iff_eq (pow_ne_zero _ (hp.ne_zero (NeZero.ne _)))).mp he.symm)
  refine ⟨r, fun X t => ?_⟩
  simp_rw [Finset.sum_div]
  rw [sum_comm, sum_eq_single_of_mem i hi]
  · rw [C.shift_sum]
    simp only [hpow i hi, ite_true, pow_one]
    rw [sum_eq_single_of_mem j (mem_range.mpr hj)]
    · rw [orthogonality hw hw, ite_eq_left rfl, mul_comm]
    · intro b hb hbj
      rw [orthogonality (modeRoot_pow _ _) hw,
        ite_eq_right ((modeRoot_inj (mem_range.mp hb) hj).not.mpr hbj), mul_zero]
  · intro k hk hki
    rw [C.shift_sum]
    refine sum_eq_zero fun b _ => ?_
    rw [hpow k hk, ite_eq_right hki, pow_zero, orthogonality (one_pow _) hw,
      ite_eq_right hne, mul_zero]

private lemma average_bound {d : ℕ} [NeZero d] {w z : ℂ} (hw : w ^ d = 1) (f : ℕ → ℂ)
    (hs : ∑ n ∈ range d, f n / w ^ n = d * z) {M : ℝ} (hm : ∀ n, ‖f n‖ ≤ M) :
    ‖z‖ ≤ M := by
  have hh : ‖∑ n ∈ range d, f n / w ^ n‖ ≤ ∑ _n ∈ range d, M := by
    refine norm_sum_le_of_le _ fun n _ => ?_
    rw [norm_div, norm_pow, norm_eq_one_of_pow_eq_one hw (NeZero.ne _), one_pow, div_one]
    exact hm n
  rw [hs, norm_mul, norm_natCast, sum_const, card_range, nsmul_eq_mul] at hh
  exact (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr (NeZero.pos d))).mp hh

private lemma prefix_mode_bound {X t : ℂ} {i j N : ℕ} (hi : i < N)
    (hj : j < C.prime i ^ 2) (hn : j ≠ C.prime i ^ 2 / 2)
    {M : ℝ} (h : ∀ n : ℕ, ‖∑ k ∈ range N, C.term k X (t + n)‖ ≤ M) :
    ‖C.spectrum i X j‖ * Real.exp (modeRate (C.prime i ^ 2) j * t.im) ≤ M := by
  obtain ⟨r, hr⟩ := C.isolate_mode (mem_range.mpr hi) hj hn
  rw [← norm_tone, ← norm_mul]
  refine average_bound (z := C.spectrum i X j * tone (C.prime i ^ 2) j t)
    (modeRoot_pow (C.prime i ^ 2) j)
    (fun n => ∑ k ∈ range N, C.term k X (t + ↑(r * n : ℕ))) ?_ (fun n => h (r * n))
  exact hr X t

/-- A bound on all forward integer translates at any fixed height also
bounds each nonconstant mode, with no loss in the multiplicative constant. -/
theorem wave_mode_bound {X t : ℂ} (hx : ‖X‖ < 1) {i j : ℕ}
    (hj : j < C.prime i ^ 2) (hn : j ≠ C.prime i ^ 2 / 2)
    {M : ℝ} (h : ∀ n : ℕ, ‖C.wave X (t + n)‖ ≤ M) :
    ‖C.spectrum i X j‖ * Real.exp (modeRate (C.prime i ^ 2) j * t.im) ≤ M := by
  have hl := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have ht : Filter.Tendsto (fun N : ℕ => M + 3 * Real.exp (Real.pi * |t.im|) * (1 / 2) ^ N)
      Filter.atTop (𝓝 M) := by
    simpa using (hl.const_mul (3 * Real.exp (Real.pi * |t.im|))).const_add M
  refine ge_of_tendsto ht ?_
  filter_upwards [Filter.eventually_gt_atTop i] with N hN
  apply C.prefix_mode_bound (X := X) (t := t) hN hj hn
  intro n
  have he := C.wave_tail_bound hx (t + n) N
  rw [add_im, natCast_im, add_zero] at he
  exact (norm_le_norm_add_norm_sub _ _).trans (add_le_add (h n) he)

/-- Even without monotonicity of the auxiliary primes, the spectrum reaches
arbitrarily close to the upper growth rate `π`. -/
theorem exists_mode_above {X : ℂ} (hx : ‖X‖ < 1) {B : ℝ} (hB : B < Real.pi) :
    ∃ i j : ℕ, j < C.prime i ^ 2 / 2 ∧ C.spectrum i X j ≠ 0 ∧ B < modeRate (C.prime i ^ 2) j := by
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * Real.pi / (Real.pi - B))
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := (Set.infinite_range_of_injective C.distinct).exists_gt n
  obtain ⟨j, hj, hj'⟩ := C.exists_spectrum_ne_zero i hx
  have hpi : 2 * C.prime i ≤ C.prime i ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul_right _ (C.isPrime i).two_le
  refine ⟨i, j, by omega, hj', ?_⟩
  have hp : (0 : ℝ) < C.prime i := by exact_mod_cast (C.isPrime i).pos
  have hgt := (div_lt_iff₀ (sub_pos.mpr hB)).mp
    (hn.trans (show (n : ℝ) < C.prime i by exact_mod_cast hi))
  have hc : (C.prime i : ℝ) ^ 2 + 2 * j ≤
      2 * (↑(C.prime i ^ 2 / 2 : ℕ) : ℝ) + 2 * C.prime i := by
    exact_mod_cast (show C.prime i ^ 2 + 2 * j ≤ 2 * (C.prime i ^ 2 / 2) + 2 * C.prime i by omega)
  rw [modeRate, Nat.cast_pow, lt_div_iff₀ (by positivity)]
  linarith only [mul_lt_mul_of_pos_right hgt hp, mul_le_mul_of_nonneg_left hc Real.pi_pos.le]

/-- On every sufficiently high horizontal line there is a violating point
whose real part is a nonnegative integer. -/
theorem wave_type_on_lines {X : ℂ} (hx : ‖X‖ < 1) (A : ℝ) {B : ℝ} (hB : B < Real.pi) :
    ∃ Y : ℝ, 0 ≤ Y ∧ ∀ y : ℝ, Y ≤ y →
      ∃ n : ℕ, ‖C.wave X (↑y * I + n)‖ > A * Real.exp (B * y) := by
  obtain ⟨i, j, hj, hc, hrate⟩ := C.exists_mode_above hx hB
  let R := modeRate (C.prime i ^ 2) j
  let c := ‖C.spectrum i X j‖
  have hp : 0 < c := norm_pos_iff.mpr hc
  have hd : 0 < R - B := sub_pos.mpr hrate
  refine ⟨(|A| / c) / (R - B), by positivity, fun y hy => ?_⟩
  by_contra! h
  have hbound : c * Real.exp (R * y) ≤ A * Real.exp (B * y) := by
    simpa only [mul_I_im, ofReal_re] using
      C.wave_mode_bound hx (show j < C.prime i ^ 2 by omega) hj.ne h
  have hdiv := (div_le_iff₀ (Real.exp_pos (B * y))).mpr hbound
  rw [mul_div_assoc, ← Real.exp_sub, ← sub_mul] at hdiv
  apply (not_lt_of_ge hdiv)
  calc
    A ≤ |A| := le_abs_self _
    _ = c * (|A| / c) := (mul_div_cancel₀ _ hp.ne').symm
    _ ≤ c * ((R - B) * y) := by
      rw [mul_comm (R - B)]
      exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hd).mp hy) hp.le
    _ < _ := mul_lt_mul_of_pos_left ((lt_add_one _).trans_le (Real.add_one_le_exp _)) hp

/-- The bound `wave_bound` is sharp in its exponent for this wave at each
fixed disk parameter. -/
theorem wave_type_sharp {X : ℂ} (hx : ‖X‖ < 1) (A : ℝ) {B : ℝ} (hB : B < Real.pi) :
    ∃ t : ℂ, ‖C.wave X t‖ > A * Real.exp (B * |t.im|) := by
  obtain ⟨Y, hY, h⟩ := C.wave_type_on_lines hx A hB
  obtain ⟨n, hn⟩ := h Y le_rfl
  refine ⟨↑Y * I + n, ?_⟩
  simpa only [add_im, mul_I_im, ofReal_re, natCast_im, add_zero, abs_of_nonneg hY] using hn

theorem wave_type_iff {X : ℂ} (hx : ‖X‖ < 1) (B : ℝ) :
    (∃ A : ℝ, ∀ t : ℂ, ‖C.wave X t‖ ≤ A * Real.exp (B * |t.im|)) ↔ Real.pi ≤ B := by
  constructor
  · rintro ⟨A, hA⟩
    by_contra! h
    obtain ⟨t, ht⟩ := C.wave_type_sharp hx A h
    exact not_lt_of_ge (hA t) ht
  · intro h
    refine ⟨3, fun t => (C.wave_bound hx t).trans ?_⟩
    gcongr

end Code
end TorsionFields.RayWave
