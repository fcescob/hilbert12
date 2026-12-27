import Universal.Spectrum

noncomputable section
open Finset
open scoped Classical
namespace TorsionFields
open Hilbert12.TorsionSeparation (factorialCoeff_decay)

private lemma prime_cost {p : ℕ} (hp : 2 ≤ p) :
    p ^ 3 ≤ (if p = 2 then 8 else 1) * (if p = 3 then 2 else 1) * (p - 1) ^ 4 := by
  by_cases h₂ : p = 2
  · subst p; decide
  by_cases h₃ : p = 3
  · subst p; decide
  rw [ite_eq_right h₂, ite_eq_right h₃, one_mul, one_mul]
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ p by omega)
  rw [show 4 + t - 1 = 3 + t by omega]
  ring_nf
  omega

/-- The fourth-power form of the elementary totient lower bound avoids fractional powers. -/
theorem totient_fourth_bound (n : ℕ) : n ^ 3 ≤ (3 * n.totient) ^ 4 := by
  let P := ∏ p ∈ n.primeFactors, p
  let Q := ∏ p ∈ n.primeFactors, (p - 1)
  have hPQ : P ^ 3 ≤ 3 ^ 4 * Q ^ 4 := by
    calc
      _ = ∏ p ∈ n.primeFactors, p ^ 3 := by rw [prod_pow]
      _ ≤ ∏ p ∈ n.primeFactors,
          (if p = 2 then 8 else 1) * (if p = 3 then 2 else 1) * (p - 1) ^ 4 := by
        exact prod_le_prod fun p hp => prime_cost (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ 3 ^ 4 * Q ^ 4 := by
        rw [prod_mul_distrib, prod_mul_distrib, prod_pow, prod_ite_eq', prod_ite_eq']
        exact Nat.mul_le_mul_right _ (by split_ifs <;> decide)
  let t := n / P
  have ht : t ^ 3 ≤ t ^ 4 := by
    by_cases hz : t = 0
    · rw [hz]; decide
    exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero hz) (by decide)
  have hn : n = t * P := (Nat.div_mul_cancel (Nat.prod_primeFactors_dvd n)).symm
  have hφ : n.totient = t * Q := Nat.totient_eq_div_primeFactors_mul n
  calc
    n ^ 3 = t ^ 3 * P ^ 3 := by rw [← mul_pow, ← hn]
    _ ≤ t ^ 4 * (3 ^ 4 * Q ^ 4) := Nat.mul_le_mul ht hPQ
    _ = _ := by rw [hφ]; ring

lemma margin_pos {J : ℕ} (hJ : 2 ≤ J) : 0 < margin J := by
  have hc := card_pos hJ
  have hd : 0 < d J := factorialCoeff_decay.pos _ hJ
  unfold margin
  positivity

theorem large_order_bound {J D n : ℕ} [NeZero n] (hJ : 2 ≤ J)
    (hn : (12 * (D : ℝ) / margin J) ^ 4 < n) :
    4 * ((D : ℝ) * Real.sqrt n / n.totient) < margin J := by
  have ha := margin_pos hJ
  have hnp : 0 < (n : ℝ) := by exact_mod_cast NeZero.pos n
  have hp : 0 < (n.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos n)
  have hφ : (n : ℝ) ^ 3 ≤ (3 * (n.totient : ℝ)) ^ 4 := by
    exact_mod_cast totient_fourth_bound n
  rw [div_pow, div_lt_iff₀ (by positivity)] at hn
  rw [← mul_div_assoc, div_lt_iff₀ hp]
  apply lt_of_pow_lt_pow_left₀ 4 (by positivity)
  apply lt_of_mul_lt_mul_left _ (by norm_num : (0 : ℝ) ≤ 3 ^ 4)
  calc
    _ = (12 * (D : ℝ)) ^ 4 * n ^ (2 : ℕ) := by
      rw [← mul_pow, show 3 * (4 * ((D : ℝ) * Real.sqrt n)) = 12 * D * Real.sqrt n by ring,
        mul_pow, show (4 : ℕ) = 2 * 2 by decide, pow_mul (Real.sqrt _),
        Real.sq_sqrt (Nat.cast_nonneg _)]
    _ < (n * margin J ^ 4) * (n : ℝ) ^ 2 := mul_lt_mul_of_pos_right hn (by positivity)
    _ = (n : ℝ) ^ 3 * margin J ^ 4 := by ring
    _ ≤ (3 * (n.totient : ℝ)) ^ 4 * margin J ^ 4 := by gcongr
    _ = _ := by ring

private def cost (k : ℕ) := 3 * d k * k * 4 ^ (k - 1)

private lemma cost_step {k : ℕ} (hk : 2 ≤ k) : cost (k + 1) ≤ 3 / 4 * cost k := by
  have hd : 0 < d k := factorialCoeff_decay.pos k hk
  have hk' : (k : ℝ) + 1 ≤ 3 / 2 * k := by
    linarith [show 2 ≤ (k : ℝ) by exact_mod_cast hk]
  unfold cost
  rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  calc
    _ ≤ 3 * (d k / 8) * (3 / 2 * k) * 4 ^ k := by
      gcongr
      exact factorialCoeff_decay.step k hk
    _ = _ := by
      rw [show (4 : ℝ) ^ k = 4 ^ (k - 1) * 4 by rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
      ring

/-- A telescoping bound for the full cost of all mixed frequencies through level `n`. -/
theorem mixed_cost_le {n : ℕ} (hn : 2 ≤ n) :
    (∑ k : Levels n, 3 * d k.val * k.val * 4 ^ (k.val - 1)) ≤ 3/4 := by
  let f (k : ℕ) := -(4 * cost k)
  change (∑ k : ↥(Icc 2 n), cost k.val) ≤ 3/4
  rw [sum_coe_sort, ← Ico_add_one_right_eq_Icc]
  calc
    _ ≤ ∑ k ∈ Ico 2 (n + 1), (f (k + 1) - f k) := by
      refine sum_le_sum fun k hk => ?_
      unfold f
      linarith only [cost_step (mem_Ico.mp hk).1]
    _ = f (n + 1) - f 2 := sum_Ico_sub f (by omega)
    _ ≤ 4 * cost 2 := by
      have hd : 0 < d (n + 1) := factorialCoeff_decay.pos _ (by omega)
      have hc : 0 ≤ cost (n + 1) := by unfold cost; positivity
      unfold f
      linarith only [hc]
    _ ≤ 3/4 := by
      have hd : d 2 ≤ 1 / 128 := factorialCoeff_decay.initial
      norm_num [cost]
      linarith

end TorsionFields
