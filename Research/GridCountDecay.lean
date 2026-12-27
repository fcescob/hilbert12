import Research.GridCountRank
import Mathlib.Analysis.SpecificLimits.Basic

/-! Numerical consequences of the product bound, including summability of
the zero proportions over prime-power levels. -/

noncomputable section
namespace TorsionFields.Rigidity.GridCount
open scoped Classical
open Finset

variable {σ : Type*}

/-- The box lost along its faces has size at most the sum of the slab
sizes. Clearing the denominator keeps the formula valid in dimension zero. -/
theorem box_defect (s : Finset σ) (N : ℕ) (b : σ → ℕ) :
    N ^ s.card * N ≤ (∏ i ∈ s, (N - b i)) * N + (∑ i ∈ s, b i) * N ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi, prod_insert hi, sum_insert hi, pow_succ]
    let P := ∏ j ∈ s, (N - b j)
    have hp : P ≤ N ^ s.card := prod_le_pow_card _ _ _ (fun j _ => Nat.sub_le _ _)
    calc
      _ ≤ (P * N + (∑ j ∈ s, b j) * N ^ s.card) * N := Nat.mul_le_mul_right _ ih
      _ = (N * P + (∑ j ∈ s, b j) * N ^ s.card) * N := by rw [mul_comm P]
      _ ≤ (((N - b i) + b i) * P + (∑ j ∈ s, b j) * N ^ s.card) * N := by
        gcongr
        omega
      _ = (N - b i) * P * N + (b i * P + (∑ j ∈ s, b j) * N ^ s.card) * N := by ring
      _ ≤ (N - b i) * P * N + (b i * N ^ s.card + (∑ j ∈ s, b j) * N ^ s.card) * N := by
        gcongr
      _ = _ := by unfold P; ring

variable [Fintype σ] {N : ℕ} {b : σ →₀ ℕ}

/-- The zero proportion is at most `(∑ bᵢ)/N`, with denominators cleared. -/
theorem zero_mul_le_of_product {A : Type*} [Zero A] {v : (σ → Fin N) → A}
    (hv : ∏ i, (N - b i) ≤ Fintype.card {j // v j ≠ 0}) :
    Fintype.card {j // v j = 0} * N ≤ (∑ i, b i) * N ^ Fintype.card σ := by
  have hcard : Fintype.card (σ → Fin N) = N ^ Fintype.card σ := by
    rw [Fintype.card_fun, Fintype.card_fin]
  have hle := Fintype.card_subtype_le (fun j => v j = 0)
  rw [hcard] at hle
  change _ ≤ Fintype.card {j // ¬ v j = 0} at hv
  rw [Fintype.card_subtype_compl, hcard] at hv
  have h := box_defect univ N b
  rw [card_univ] at h
  have h' := Nat.mul_le_mul_right N ((Nat.le_sub_iff_add_le hle).mp hv)
  rw [add_mul] at h'
  exact Nat.le_of_add_le_add_left (h'.trans h)

/-- The explicit `O(N^(d-1))` bound. -/
theorem zero_le_of_product {A : Type*} [Zero A] {v : (σ → Fin N) → A} (hN : 0 < N)
    (hv : ∏ i, (N - b i) ≤ Fintype.card {j // v j ≠ 0}) :
    Fintype.card {j // v j = 0} ≤ (∑ i, b i) * N ^ (Fintype.card σ - 1) := by
  apply Nat.le_of_mul_le_mul_right _ hN
  rw [mul_assoc, ← pow_succ]
  exact (zero_mul_le_of_product hv).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right hN (by omega)))

variable {p d C : ℕ} {z : ℕ → ℕ}

/-- Pointwise geometric majorant, allowing arbitrary grids at each level. -/
theorem density_le (hp : 1 < p) (hz : ∀ n, z n * p ^ n ≤ C * (p ^ n) ^ d) (n : ℕ) :
    (z n : ℝ) / ((p : ℝ) ^ n) ^ d ≤ C * ((p : ℝ)⁻¹) ^ n := by
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp
  rw [inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast hz n

/-- No independence of the grids at different levels is required. -/
theorem summable_densities (hp : 1 < p) (hz : ∀ n, z n * p ^ n ≤ C * (p ^ n) ^ d) :
    Summable (fun n => (z n : ℝ) / ((p : ℝ) ^ n) ^ d) := by
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp
  have hs := summable_geometric_of_lt_one (show 0 ≤ (p : ℝ)⁻¹ by positivity)
    (inv_lt_one_of_one_lt₀ hp')
  exact Summable.of_nonneg_of_le (fun _ => by positivity) (density_le hp hz)
    (hs.mul_left (C : ℝ))

end TorsionFields.Rigidity.GridCount
