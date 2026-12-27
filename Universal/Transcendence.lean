import Universal.TranscendencePole
import Universal.TranscendenceTail

noncomputable section
open Finset Metric
open scoped Classical
namespace TorsionFields
namespace Transcendence

/-- The order at zero of the pole of `W q k`. -/
private def height (k : ℕ) : ℕ := ∑ j ∈ Ico 1 k, j

private theorem height_mono : Monotone height := by
  intro i k hik
  exact sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico le_rfl hik) (fun _ _ _ => Nat.zero_le _)

private theorem height_lt {i k : ℕ} (hi : 1 ≤ i) (hik : i < k) : height i < height k := by
  refine lt_of_lt_of_le ?_ (height_mono (Nat.succ_le_of_lt hik))
  rw [height, height, sum_Ico_succ_top hi]
  omega

private def numerator (k : ℕ) (q : ℂ) : ℂ :=
  ∏ j ∈ Ico 1 k, (1 - q^j) * (q^j - 1)

private theorem numerator_eq (k : ℕ) {q : ℂ} (hq : q ≠ 0) :
    numerator k q = q ^ height k * W q k := by
  rw [numerator, height, ← prod_pow_eq_pow_sum, W, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  have hj := pow_ne_zero j hq
  field_simp

private theorem norm_numerator_zero (k : ℕ) : ‖numerator k 0‖ = 1 := by
  rw [numerator, norm_prod]
  refine prod_eq_one fun j hj => ?_
  have hj' := (mem_Ico.mp hj).1
  simp [zero_pow (by omega : j ≠ 0)]

/-- The first `k` levels multiplied through by `q ^ height k`, with the
negative powers canceled so that the value at zero is retained. -/
private def cleared (k : ℕ) (X q : ℂ) : ℂ :=
  q ^ height k * (2 + q) + ∑ i ∈ range (k+1),
    if 2 ≤ i then q ^ (height k - height i) * ((d i : ℂ) * numerator i q * B i X 1) else 0

private theorem cleared_diff (k : ℕ) (X : ℂ) : Differentiable ℂ (cleared k X) := by
  unfold cleared numerator
  apply Differentiable.add
  · fun_prop
  refine Differentiable.fun_sum fun i _ => ?_
  by_cases h : 2 ≤ i <;> simp only [h, ↓reduceIte] <;> fun_prop

private theorem cleared_eq (k : ℕ) (X : ℂ) {q : ℂ} (hq : q ≠ 0) :
    cleared k X q = q ^ height k * (2 + q + ∑ i ∈ range (k+1), term i X q 1) := by
  rw [cleared, mul_add _ (2 + q), mul_sum]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have hi' : height i ≤ height k := height_mono (Nat.le_of_lt_succ (mem_range.mp hi))
  by_cases h : 2 ≤ i
  · rw [term, ite_eq_left h, ite_eq_left h, numerator_eq i hq]
    conv_rhs => rw [show q ^ height k = q ^ (height k - height i) * q ^ height i by
      rw [← pow_add, Nat.sub_add_cancel hi']]
    ring
  · simp [term, h]

private theorem norm_cleared_zero (X : ℂ) {k : ℕ} (hk : 2 ≤ k) :
    ‖cleared k X 0‖ = d k * ‖B k X 1‖ := by
  have hp : 0 < height k := lt_of_le_of_lt (Nat.zero_le _) (height_lt le_rfl hk)
  have hd : 0 < d k := Hilbert12.TorsionSeparation.factorialCoeff_decay.pos _ hk
  rw [cleared, zero_pow hp.ne', zero_mul, zero_add, sum_range_succ]
  rw [sum_eq_zero, zero_add]
  · simp [hk, norm_numerator_zero, Real.norm_of_nonneg hd.le]
  · intro i hi
    by_cases h : 2 ≤ i
    · have hlt := height_lt (by omega : 1 ≤ i) (mem_range.mp hi)
      simp [zero_pow (Nat.sub_pos_of_lt hlt).ne']
    · simp [h]

/-- The value at zero of the cleared truncation is too large to be the error
of a holomorphic function bounded on the unit circle by the tail estimate. -/
private theorem not_pole {X : ℂ} (hlo : ∀ k, 2 ≤ k → 1 < ‖B k X 1‖)
    (hhi : ∀ k, 2 ≤ k → ‖B k X 1‖ ≤ 3) (m : ℕ)
    (hpole : ∀ n : ℕ, m < n → Differentiable ℂ (fun q => q^n * F X q)) : False := by
  let k := m + 2
  have hk : 2 ≤ k := by omega
  have hm : m < height k := by
    rw [height, show k = m+1+1 by rfl, sum_Ico_succ_top (by omega : 1 ≤ m+1)]
    omega
  let G := fun q : ℂ => q ^ height k * F X q - cleared k X q
  have hG : Differentiable ℂ G := (hpole _ hm).sub (cleared_diff k X)
  have hcircle : ∀ q ∈ frontier (ball (0 : ℂ) 1), ‖G q‖ ≤ d k := by
    intro q hq
    have hq1 : ‖q‖ = 1 := by simpa [mem_sphere] using frontier_ball_subset_sphere hq
    have hq0 : q ≠ 0 := norm_ne_zero_iff.mp (by rw [hq1]; norm_num)
    dsimp only [G]
    rw [cleared_eq k X hq0, ← mul_sub, norm_mul, norm_pow, hq1, one_pow, one_mul]
    exact truncation_error hq1 hhi hk
  have hzero : ‖G 0‖ ≤ d k := Complex.norm_le_of_forall_mem_frontier_norm_le
    isBounded_ball hG.diffContOnCl hcircle (subset_closure (mem_ball_self zero_lt_one))
  have hn : height k ≠ 0 := by omega
  dsimp only [G] at hzero
  rw [zero_pow hn, zero_mul, zero_sub, norm_neg, norm_cleared_zero X hk] at hzero
  have hd : 0 < d k := Hilbert12.TorsionSeparation.factorialCoeff_decay.pos _ hk
  exact (not_lt_of_ge hzero) (lt_mul_of_one_lt_right hd (hlo k hk))

end Transcendence

/-- Transcendence in `q`: no nonzero polynomial in the value, with polynomial
coefficients in `q`, vanishes on the punctured plane. -/
theorem F_transcendental {X : ℂ}
    (hlo : ∀ k, 2 ≤ k → 1 < ‖B k X 1‖) (hhi : ∀ k, 2 ≤ k → ‖B k X 1‖ ≤ 3)
    (hF : ∀ q, q ≠ 0 → DifferentiableAt ℂ (F X) q)
    (P : Polynomial (Polynomial ℂ)) (hP : P ≠ 0) :
    ∃ q : ℂ, q ≠ 0 ∧ P.eval₂ (Polynomial.evalRingHom q) (F X q) ≠ 0 := by
  by_contra! h
  obtain ⟨m, hm⟩ := Transcendence.pole_of_relation hF hP h
  exact Transcendence.not_pole hlo hhi m hm

end TorsionFields
