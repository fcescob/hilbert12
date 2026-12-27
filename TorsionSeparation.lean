module

public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Quadratic separation for the finite torsion evaluations. -/

@[expose] public noncomputable section

namespace Hilbert12.TorsionSeparation

open Finset

/-- The factor indexed by `k` itself is not included. -/
def W (q : ℂ) (k : ℕ) : ℝ := ∏ a ∈ Ico 1 k, ‖1 - q ^ a‖ ^ 2

def tail (c : ℕ → ℝ) (q : ℂ) (b : ℕ → ℂ) (j N : ℕ) : ℂ :=
  ∑ k ∈ Ico j (N + 1), (c k * W q k) • b k

/-- The interval of indices is `2 ≤ k ≤ N`, empty if `N < 2`. -/
def F (c : ℕ → ℝ) (N : ℕ) (q : ℂ) (b : ℕ → ℂ) : ℂ := 2 + (q + tail c q b 2 N)

structure Decay (c : ℕ → ℝ) : Prop where
  pos : ∀ k, 2 ≤ k → 0 < c k
  initial : c 2 ≤ 1 / 128
  step : ∀ k, 2 ≤ k → c (k + 1) ≤ c k / 8

def Bounded (b : ℕ → ℂ) (N : ℕ) : Prop := ∀ k, 2 ≤ k → k ≤ N → ‖b k‖ ≤ 3

def factorialCoeff (k : ℕ) : ℝ := 1 / (Nat.factorial (2 * k ^ 2) : ℝ)

theorem factorialCoeff_decay : Decay factorialCoeff where
  pos k _ := by
    unfold factorialCoeff
    have := Nat.factorial_pos (2 * k ^ 2)
    positivity
  initial := by norm_num [factorialCoeff, Nat.factorial]
  step k hk := by
    have h : Nat.factorial (2 * k ^ 2) * 8 ≤ Nat.factorial (2 * (k + 1) ^ 2) := by
      calc
        _ ≤ Nat.factorial (2 * k ^ 2) * (2 * k ^ 2 + 1) :=
          Nat.mul_le_mul_left _ (by nlinarith)
        _ = Nat.factorial (2 * k ^ 2 + 1) := by rw [Nat.factorial_succ, mul_comm]
        _ ≤ _ := Nat.factorial_le (by nlinarith)
    unfold factorialCoeff
    rw [div_div]
    have := Nat.factorial_pos (2 * k ^ 2)
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast h)

variable {c : ℕ → ℝ} {q q' : ℂ} {b b' : ℕ → ℂ} {j N : ℕ}

theorem W_nonneg (q : ℂ) (k : ℕ) : 0 ≤ W q k :=
  prod_nonneg fun _ _ => sq_nonneg _

theorem W_two (q : ℂ) : W q 2 = ‖1 - q‖ ^ 2 := by
  rw [W, prod_Ico_succ_top (show 1 ≤ 1 by decide)]
  simp

theorem W_succ (q : ℂ) (hj : 1 ≤ j) : W q (j + 1) = W q j * ‖1 - q ^ j‖ ^ 2 :=
  prod_Ico_succ_top hj _

private theorem weight_step (hc : Decay c) (hj : 2 ≤ j) (q : ℂ) :
    c (j + 1) * W q (j + 1) ≤ (c j * W q j) * ‖1 - q ^ j‖ ^ 2 / 8 := by
  calc
    _ ≤ c j / 8 * W q (j + 1) := mul_le_mul_of_nonneg_right (hc.step j hj) (W_nonneg _ _)
    _ = _ := by rw [W_succ q (by omega)]; ring

private theorem weight_half (hc : Decay c) (hj : 2 ≤ j) (hq : ‖q‖ = 1) :
    c (j + 1) * W q (j + 1) ≤ c j * W q j / 2 := by
  have h : ‖1 - q ^ j‖ ≤ 2 := by
    simpa [norm_pow, hq, one_add_one_eq_two] using norm_sub_le (1 : ℂ) (q ^ j)
  have hs := (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)).mpr h
  have hd := mul_nonneg (hc.pos j hj).le (W_nonneg q j)
  linarith only [weight_step hc hj q, mul_le_mul_of_nonneg_left hs hd]

/-- Telescope `6 dₖ - 6 dₖ₊₁ ≥ 3 dₖ` for `dₖ = cₖ Wₖ`; no division by a
possibly vanishing product is needed. -/
theorem norm_tail_le (hc : Decay c) (hq : ‖q‖ = 1) (hb : Bounded b N) (hj : 2 ≤ j) :
    ‖tail c q b j N‖ ≤ 6 * (c j * W q j) := by
  have hd (k : ℕ) (hk : 2 ≤ k) := mul_nonneg (hc.pos k hk).le (W_nonneg q k)
  by_cases h : j ≤ N + 1
  · let g (k : ℕ) := -(6 * (c k * W q k))
    calc
      _ ≤ ∑ k ∈ Ico j (N + 1), ‖(c k * W q k) • b k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Ico j (N + 1), (g (k + 1) - g k) := by
        refine sum_le_sum fun k hk => ?_
        obtain ⟨hl, hu⟩ := mem_Ico.mp hk
        have hk2 := hj.trans hl
        rw [norm_smul, Real.norm_of_nonneg (hd k hk2)]
        dsimp [g]
        linarith only [weight_half hc hk2 hq,
          mul_le_mul_of_nonneg_left (hb k hk2 (by omega)) (hd k hk2)]
      _ = g (N + 1) - g j := sum_Ico_sub g h
      _ ≤ _ := by dsimp [g]; linarith only [hd (N + 1) (hj.trans h)]
  · rw [tail, Ico_eq_empty_of_le (le_of_not_ge h), sum_empty, norm_zero]
    exact mul_nonneg (by norm_num) (hd j hj)

private theorem norm_tail_two (hc : Decay c) (hq : ‖q‖ = 1) (hb : Bounded b N) :
    ‖tail c q b 2 N‖ ≤ 3 / 64 * ‖1 - q‖ ^ 2 := by
  have h := norm_tail_le hc hq hb (le_refl 2)
  rw [W_two] at h
  linarith only [h, mul_le_mul_of_nonneg_right hc.initial (sq_nonneg ‖1 - q‖)]

private theorem chord_sq_le (hq : ‖q‖ = 1) (hq' : ‖q'‖ = 1) :
    ‖1 - q'‖ ^ 2 ≤ ‖1 - q‖ ^ 2 + 4 * ‖q - q'‖ := by
  have h : ‖1 - q'‖ - ‖1 - q‖ ≤ ‖q - q'‖ := by
    simpa [sub_sub_sub_cancel_left] using norm_sub_norm_le (1 - q') (1 - q)
  have hs : ‖1 - q'‖ + ‖1 - q‖ ≤ 4 := by
    have a := norm_sub_le (1 : ℂ) q
    have a' := norm_sub_le (1 : ℂ) q'
    rw [norm_one, hq] at a
    rw [norm_one, hq'] at a'
    linarith only [a, a']
  linarith only [mul_le_mul h hs (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)]

/-- A collision forces the two arguments to be quadratically close, without
assuming that either argument is torsion or that the coefficient lists agree. -/
theorem argument_separation (hc : Decay c) (hq : ‖q‖ = 1) (hq' : ‖q'‖ = 1)
    (hb : Bounded b N) (hb' : Bounded b' N) (he : F c N q b = F c N q' b') :
    ‖q - q'‖ ≤ 3 / 26 * ‖1 - q‖ ^ 2 := by
  have h : q - q' = tail c q' b' 2 N - tail c q b 2 N := by
    apply sub_eq_sub_iff_add_eq_add.mpr
    rw [add_comm (tail c q' b' 2 N)]
    exact add_left_cancel he
  have ht := norm_sub_le (tail c q' b' 2 N) (tail c q b 2 N)
  rw [← h] at ht
  linarith only [ht, norm_tail_two hc hq hb, norm_tail_two hc hq' hb', chord_sq_le hq hq']

private theorem F_split (c : ℕ → ℝ) (q : ℂ) (b : ℕ → ℂ) (hj : 2 ≤ j) (hjN : j ≤ N) :
    F c N q b = 2 + (q + ((∑ k ∈ Ico 2 j, (c k * W q k) • b k) +
      ((c j * W q j) • b j + tail c q b (j + 1) N))) := by
  unfold F tail
  rw [← sum_Ico_consecutive _ (show 2 ≤ j + 1 by omega) (Nat.succ_le_succ hjN),
    sum_Ico_succ_top hj, add_assoc]

/-- Only indices strictly before `j` have to agree. The estimate is uniform
in the truncation and the product at `j + 1` is allowed to vanish. -/
theorem coefficient_separation (hc : Decay c) (hq : ‖q‖ = 1)
    (hb : Bounded b N) (hb' : Bounded b' N) (he : F c N q b = F c N q b')
    (hj : 2 ≤ j) (hjN : j ≤ N) (hW : W q j ≠ 0)
    (hprev : ∀ k ∈ Ico 2 j, b k = b' k) :
    ‖b j - b' j‖ ≤ 3 / 2 * ‖1 - q ^ j‖ ^ 2 := by
  have hpre : (∑ k ∈ Ico 2 j, (c k * W q k) • b k) =
      ∑ k ∈ Ico 2 j, (c k * W q k) • b' k := by
    exact sum_congr rfl fun k hk => by rw [hprev k hk]
  rw [F_split c q b hj hjN, F_split c q b' hj hjN, hpre] at he
  have h : (c j * W q j) • (b j - b' j) = tail c q b' (j + 1) N - tail c q b (j + 1) N := by
    rw [smul_sub, sub_eq_sub_iff_add_eq_add, add_comm (tail c q b' (j + 1) N)]
    exact add_left_cancel (add_left_cancel (add_left_cancel he))
  have hd := mul_pos (hc.pos j hj) (lt_of_le_of_ne (W_nonneg q j) (Ne.symm hW))
  have ht := norm_sub_le (tail c q b' (j + 1) N) (tail c q b (j + 1) N)
  rw [← h, norm_smul, Real.norm_of_nonneg hd.le] at ht
  apply le_of_mul_le_mul_left _ hd
  have hj' : 2 ≤ j + 1 := by omega
  linarith only [ht, norm_tail_le hc hq hb hj', norm_tail_le hc hq hb' hj', weight_step hc hj q]

/-! At the principal `n`th root, the quadratic errors shrink faster than
the minimum distance to a different `n`th root. -/

open Filter Topology

def principal (n : ℕ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / n)

theorem W_ne_zero_of_primitive {n : ℕ} (h : IsPrimitiveRoot q n) (hj : j ≤ n) :
    W q j ≠ 0 := by
  refine prod_ne_zero_iff.mpr fun a ha => pow_ne_zero 2 ?_
  obtain ⟨hl, hu⟩ := mem_Ico.mp ha
  exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr
    (h.pow_ne_one_of_pos_of_lt (by omega) (hu.trans_le hj)).symm)

private theorem root_gap_one {z : ℂ} {n : ℕ} (hn : 0 < n) (hz : z ^ n = 1) (hne : z ≠ 1) :
    1 ≤ (n : ℝ) * ‖z - 1‖ := by
  have hu := Complex.norm_eq_one_of_pow_eq_one hz hn.ne'
  have hs : ∑ i ∈ range n, z ^ i = 0 := by
    have h := geom_sum_mul z n
    rw [hz, sub_self] at h
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hne)
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hn : (0 : ℝ) < n)
  calc
    (n : ℝ) * 1 = ‖∑ i ∈ range n, (z ^ i - 1)‖ := by rw [sum_sub_distrib, hs]; simp
    _ ≤ ∑ i ∈ range n, ‖z ^ i - 1‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ range n, (n : ℝ) * ‖z - 1‖ := by
      refine sum_le_sum fun i hi => ?_
      rw [← geom_sum_mul z i, norm_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      refine (norm_sum_le _ _).trans ?_
      simpa [norm_pow, hu] using (Nat.cast_le (α := ℝ)).mpr (mem_range.mp hi).le
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

theorem root_gap {n : ℕ} (hn : 0 < n) (hq : q ^ n = 1) (hq' : q' ^ n = 1)
    (hne : q ≠ q') : 1 ≤ (n : ℝ) * ‖q - q'‖ := by
  have hu := Complex.norm_eq_one_of_pow_eq_one hq' hn.ne'
  have h0 : q' ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  have h := root_gap_one (z := q / q') hn (by rw [div_pow, hq, hq', div_one])
    (div_ne_one_of_ne hne)
  rwa [div_sub_one h0, norm_div, hu, div_one] at h

private theorem norm_div_tendsto_zero (z : ℂ) :
    Tendsto (fun n : ℕ => ‖z / (n : ℂ)‖) atTop (𝓝 0) := by
  simp only [norm_div, norm_natCast]
  exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

theorem principal_tendsto_one : Tendsto principal atTop (𝓝 1) := by
  have h := tendsto_zero_iff_norm_tendsto_zero.mpr
    (norm_div_tendsto_zero (2 * (Real.pi : ℂ) * Complex.I))
  have h' := (Complex.continuous_exp.tendsto 0).comp h
  rw [Complex.exp_zero] at h'
  exact h'

private theorem eventually_scaled_error_lt_one :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) * (3 / 26 * ‖1 - principal n‖ ^ 2) < 1 := by
  let z := 2 * (Real.pi : ℂ) * Complex.I
  have h := norm_div_tendsto_zero z
  have h' : Tendsto (fun n : ℕ => 3 / 26 * 4 * ‖z‖ * ‖z / (n : ℂ)‖) atTop (𝓝 0) := by
    simpa using h.const_mul (3 / 26 * 4 * ‖z‖)
  filter_upwards [eventually_gt_atTop 0, h.eventually (gt_mem_nhds zero_lt_one),
    h'.eventually (gt_mem_nhds zero_lt_one)] with n hn h₁ h₂
  have hz : (n : ℝ) * ‖z / (n : ℂ)‖ = ‖z‖ := by
    rw [norm_div, norm_natCast, mul_div_cancel₀ _ (Nat.cast_pos.mpr hn).ne']
  have he : ‖1 - principal n‖ ≤ 2 * ‖z / (n : ℂ)‖ := by
    rw [norm_sub_rev]
    exact Complex.norm_exp_sub_one_le h₁.le
  calc
    _ ≤ (n : ℝ) * (3 / 26 * (2 * ‖z / (n : ℂ)‖) ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr he) (by norm_num)) (Nat.cast_nonneg _)
    _ = 3 / 26 * 4 * ((n : ℝ) * ‖z / (n : ℂ)‖) * ‖z / (n : ℂ)‖ := by ring
    _ < 1 := by rw [hz]; exact h₂

/-- For any fixed finite prefix of finite coefficient orbits, every sufficiently
large order separates the principal point and that prefix from every competitor.
The order threshold is uniform in `c`, `N` and the unconstrained tail orbits. -/
theorem eventually_torsion_separation (J : ℕ) (O : ℕ → Set ℂ)
    (hO : ∀ j ∈ Icc 2 J, (O j).Finite) :
    ∀ᶠ n : ℕ in atTop, ∀ {c : ℕ → ℝ} {N : ℕ} {q' : ℂ} {b b' : ℕ → ℂ},
      Decay c → J ≤ N → q' ^ n = 1 → Bounded b N → Bounded b' N →
      (∀ j ∈ Icc 2 J, b j ∈ O j ∧ b' j ∈ O j) →
      F c N (principal n) b = F c N q' b' →
      principal n = q' ∧ ∀ j ∈ Icc 2 J, b j = b' j := by
  have hs : ∀ᶠ n : ℕ in atTop, ∀ j ∈ Icc 2 J, ∀ x ∈ O j, ∀ y ∈ O j,
      ‖x - y‖ ≤ 3 / 2 * ‖1 - principal n ^ j‖ ^ 2 → x = y := by
    refine (Finset.eventually_all _).mpr fun j hj => ?_
    refine (eventually_all_finite (hO j hj)).mpr fun x _ => ?_
    refine (eventually_all_finite (hO j hj)).mpr fun y _ => ?_
    by_cases h : x = y
    · exact Eventually.of_forall fun _ _ => h
    have hlim : Tendsto (fun n => 3 / 2 * ‖1 - principal n ^ j‖ ^ 2) atTop (𝓝 0) := by
      simpa using (((tendsto_const_nhds (x := (1 : ℂ))).sub
        (principal_tendsto_one.pow j)).norm.pow 2).const_mul ((3 : ℝ) / 2)
    filter_upwards [hlim.eventually (gt_mem_nhds (norm_sub_pos_iff.mpr h))] with n hn
    exact fun hle => False.elim (not_lt_of_ge hle hn)
  filter_upwards [eventually_gt_atTop J, eventually_scaled_error_lt_one, hs] with n hn herr hsep
  intro c N q' b b' hc hJN hq' hb hb' hmem he
  have hn0 : 0 < n := by omega
  have hp : IsPrimitiveRoot (principal n) n := Complex.isPrimitiveRoot_exp n hn0.ne'
  have hu := hp.norm'_eq_one hn0.ne'
  have heq : principal n = q' := by
    by_contra hne
    have hd := argument_separation hc hu (Complex.norm_eq_one_of_pow_eq_one hq' hn0.ne') hb hb' he
    exact (not_le_of_gt herr) ((root_gap hn0 hp.pow_eq_one hq' hne).trans
      (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _)))
  refine ⟨heq, ?_⟩
  subst q'
  intro j hj
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    obtain ⟨hj₂, hjJ⟩ := mem_Icc.mp hj
    apply hsep j hj _ (hmem j hj).1 _ (hmem j hj).2
    refine coefficient_separation hc hu hb hb' he hj₂ (hjJ.trans hJN)
      (W_ne_zero_of_primitive hp (hjJ.trans hn.le)) ?_
    intro k hk
    obtain ⟨hk₂, hkj⟩ := mem_Ico.mp hk
    exact ih k hkj (mem_Icc.mpr ⟨hk₂, hkj.le.trans hjJ⟩)

#print axioms factorialCoeff_decay
#print axioms argument_separation
#print axioms coefficient_separation
#print axioms eventually_torsion_separation

end Hilbert12.TorsionSeparation
