import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-! Integral coefficient extraction from a grid in the maximal ideal. In one
variable we take successive divided differences, keeping the denominators on
the left. The normalized moments are integral even for arbitrarily close nodes.
Taking products extracts a prescribed coefficient in the box after reduction. -/

noncomputable section
namespace TorsionFields.Rigidity.GridCount
open scoped Classical
open Finset IsLocalRing

variable {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]

/-- The order-`b` divided difference on the first `b+1` nodes, with a common
nonzero denominator. Only the `b`-th moment survives in the residue field. -/
theorem moments {b N : ℕ} (hb : b < N) (x : Fin N → R)
    (hx : Function.Injective x) (hx₀ : ∀ i, residue R (x i) = 0) :
    ∃ (D : R) (w : Fin N → R) (u : ℕ → R), D ≠ 0 ∧
      (∀ k, ∑ i, w i * x i ^ k = D * u k) ∧
      ∀ k, residue R (u k) = if k = b then 1 else 0 := by
  induction b generalizing N with
  | zero =>
    let i : Fin N := ⟨0, hb⟩
    refine ⟨1, fun j => if i = j then 1 else 0, fun k => x i ^ k, one_ne_zero, ?_, ?_⟩
    · intro k
      simp [ite_mul]
    · intro k
      cases k <;> simp [hx₀]
  | succ b ih =>
    cases N with
    | zero => omega
    | succ N =>
      obtain ⟨D, w, u, hD, hw, hu⟩ := ih (N := N) (by omega) (fun i => x i.succ)
        (hx.comp (Fin.succ_injective N)) (fun i => hx₀ i.succ)
      let P := ∏ i : Fin N, (x i.succ - x 0)
      have hP : P ≠ 0 := prod_ne_zero_iff.mpr fun i _ =>
        sub_ne_zero.mpr (hx.ne (Fin.succ_ne_zero i))
      have hdiv (i : Fin N) : x i.succ - x 0 ∣ P := dvd_prod_of_mem _ (mem_univ i)
      choose q hq using hdiv
      let v := fun i => w i * q i
      let W : Fin (N + 1) → R := Fin.cons (-(∑ i, v i)) v
      let U : ℕ → R := Nat.rec 0 (fun k a => u k + x 0 * a)
      refine ⟨P * D, W, U, mul_ne_zero hP hD, ?_, ?_⟩
      · intro k
        induction k with
        | zero => simp [W, U, Fin.sum_univ_succ]
        | succ k ihk =>
          change _ = P * D * (u k + x 0 * U k)
          rw [mul_add, mul_left_comm (P * D) (x 0), ← ihk, mul_assoc P, ← hw,
            ← sub_eq_iff_eq_add, mul_sum, ← sum_sub_distrib, Fin.sum_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ, W, pow_succ]
          rw [show -(∑ i, v i) * (x 0 ^ k * x 0) - x 0 * (-(∑ i, v i) * x 0 ^ k) = 0 by
            ring, zero_add, mul_sum]
          refine sum_congr rfl fun i _ => ?_
          dsimp [v]
          rw [hq i]
          ring
      · intro k
        cases k with
        | zero => simp [U]
        | succ k =>
          change residue R (u k + x 0 * U k) = _
          simp [hu, hx₀]

variable {σ : Type*} [Fintype σ]

/-- Ordinary monomial value, using all coordinates including zero exponents. -/
def power (x : σ → R) (e : σ →₀ ℕ) : R := ∏ i, x i ^ e i

omit [IsDomain R] [IsLocalRing R] in
theorem power_add (x : σ → R) (e a : σ →₀ ℕ) :
    power x (e + a) = power x e * power x a := by
  simp [power, pow_add, prod_mul_distrib]

/-- Tensor product of the integral coefficient extractors. The weight function
is supported on the whole grid here, with no division by a nonunit in `R`. -/
theorem box_moments {N : ℕ} (x : σ → Fin N → R)
    (hx : ∀ i, Function.Injective (x i)) (hx₀ : ∀ i j, residue R (x i j) = 0)
    (c : σ →₀ ℕ) (hc : ∀ i, c i < N) :
    ∃ (D : R) (w : (σ → Fin N) → R) (u : (σ →₀ ℕ) → R), D ≠ 0 ∧
      (∀ e, ∑ j, w j * power (fun i => x i (j i)) e = D * u e) ∧
      ∀ e, residue R (u e) = if e = c then 1 else 0 := by
  choose D w u hD hw hu using fun i => moments (hc i) (x i) (hx i) (hx₀ i)
  refine ⟨∏ i, D i, fun j => ∏ i, w i (j i), fun e => ∏ i, u i (e i),
    prod_ne_zero_iff.mpr (fun i _ => hD i), ?_, ?_⟩
  · intro e
    simp only [power, ← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i j => w i j * x i j ^ e i)]
    exact prod_congr rfl fun i _ => hw i (e i)
  · intro e
    rw [map_prod]
    split_ifs with h
    · subst e
      simp [hu]
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp (show (e : σ → ℕ) ≠ c from
        fun he => h (Finsupp.ext (congrFun he)))
      exact prod_eq_zero (mem_univ i) (by simp [hu, hi])

end TorsionFields.Rigidity.GridCount
