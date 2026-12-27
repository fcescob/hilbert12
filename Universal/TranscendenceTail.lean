import Universal.Forms

noncomputable section
open Finset
open scoped Classical
namespace TorsionFields
namespace Transcendence

private theorem weight_bound {q : ℂ} (hq : ‖q‖ = 1) (k : ℕ) : ‖W q k‖ ≤ 4^k := by
  rw [W, norm_prod]
  calc
    _ ≤ ∏ _j ∈ Ico 1 k, (4 : ℝ) := by
      refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
      rw [norm_mul, show (4 : ℝ) = 2 * 2 by norm_num]
      refine mul_le_mul ?_ ?_ (norm_nonneg _) (by norm_num)
      · simpa [norm_pow, hq, one_add_one_eq_two] using norm_sub_le (1 : ℂ) (q^j)
      · simpa [norm_pow, hq, one_add_one_eq_two] using norm_sub_le (1 : ℂ) (q^j)⁻¹
    _ ≤ _ := by
      rw [prod_const, Nat.card_Ico]
      exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)

/-- Even after the loss on the unit circle, a whole new level costs at
most half the previous bare factorial coefficient. -/
private theorem factorial_step {k : ℕ} (hk : 2 ≤ k) :
    d (k+1) * 4^(k+1) * 3 ≤ d k / 2 := by
  have h : Nat.factorial (2*k^2) * (6 * 4^(k+1)) ≤ Nat.factorial (2*(k+1)^2) := by
    calc
      _ ≤ Nat.factorial (2*k^2) * 4^(k+3) := by
        apply Nat.mul_le_mul_left
        rw [show k+3 = 2+(k+1) by omega, pow_add 4 2]
        exact Nat.mul_le_mul_right _ (by decide : 6 ≤ 4^2)
      _ ≤ Nat.factorial (2*k^2) * (2*k^2+1).ascFactorial (k+3) := by
        apply Nat.mul_le_mul_left
        exact (Nat.pow_le_pow_left (by nlinarith : 4 ≤ 2*k^2+1) _).trans
          (Nat.pow_succ_le_ascFactorial _ _)
      _ ≤ _ := by rw [Nat.factorial_mul_ascFactorial]; exact Nat.factorial_le (by nlinarith)
  have h' : (Nat.factorial (2*k^2) : ℝ) * (6 * 4^(k+1)) ≤ Nat.factorial (2*(k+1)^2) := by
    exact_mod_cast h
  unfold d Hilbert12.TorsionSeparation.factorialCoeff
  have ha := Nat.factorial_pos (2*k^2)
  have hb := Nat.factorial_pos (2*(k+1)^2)
  field_simp
  linarith only [h']

private theorem d_shift {k : ℕ} (hk : 2 ≤ k) (n : ℕ) : d (n+k) ≤ d k * (1/2)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_add, pow_succ]
    have hp := Hilbert12.TorsionSeparation.factorialCoeff_decay.pos (n+k) (by omega)
    have hs := Hilbert12.TorsionSeparation.factorialCoeff_decay.step (n+k) (by omega)
    change 0 < d (n+k) at hp
    change d (n+k+1) ≤ d (n+k) / 8 at hs
    linarith

private theorem shift_term_bound {X q : ℂ} (hq : ‖q‖ = 1)
    (hB : ∀ i, 2 ≤ i → ‖B i X 1‖ ≤ 3) {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    ‖term (n+(k+1)) X q 1‖ ≤ d k / 2 * (1/2)^n := by
  have hi : 2 ≤ n+k := by omega
  have hj : 2 ≤ n+(k+1) := by omega
  have hp : 0 < d (n+(k+1)) := Hilbert12.TorsionSeparation.factorialCoeff_decay.pos _ hj
  rw [term, ite_eq_left hj, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hp.le]
  calc
    _ ≤ d (n+(k+1)) * 4^(n+(k+1)) * 3 := by
      gcongr
      · exact weight_bound hq _
      · exact hB _ hj
    _ ≤ d (n+k) / 2 := by rw [← Nat.add_assoc]; exact factorial_step hi
    _ ≤ _ := by linarith only [d_shift hk n]

/-- Uniform error of the finite Laurent sum, including the affine part of `F`. -/
theorem truncation_error {X q : ℂ} (hq : ‖q‖ = 1)
    (hB : ∀ i, 2 ≤ i → ‖B i X 1‖ ≤ 3) {k : ℕ} (hk : 2 ≤ k) :
    ‖F X q - (2 + q + ∑ i ∈ range (k+1), term i X q 1)‖ ≤ d k := by
  have hgeo := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)/2 < 1)).mul_left (d k / 2)
  have hbound := shift_term_bound hq hB hk
  have ht : Summable (fun n => term (n+(k+1)) X q 1) :=
    Summable.of_norm_bounded hgeo.summable hbound
  have hs : Summable (fun i => term i X q 1) := (summable_nat_add_iff (k+1)).mp ht
  rw [F, germ, ← hs.sum_add_tsum_nat_add (k+1)]
  simp only [← add_assoc, add_sub_cancel_left]
  calc
    _ ≤ ∑' n : ℕ, d k / 2 * (1/2)^n :=
      (norm_tsum_le_tsum_norm ht.norm).trans (ht.norm.tsum_le_tsum hbound hgeo.summable)
    _ = _ := by rw [hgeo.tsum_eq]; ring

end Transcendence
end TorsionFields
