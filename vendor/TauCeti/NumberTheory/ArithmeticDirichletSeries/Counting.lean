/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.NumberTheory.ArithmeticDirichletSeries.Counting. -/
module

public import Mathlib
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Weight
public import TauCeti.Order.Northcott.Basic
public import TauCeti.RingTheory.Ideal.Quotient.HasFiniteQuotients.Norm

public section

namespace TauCeti

open Filter

open scoped nonZeroDivisors NumberField

open IsDedekindDomain

variable (K : Type*) [Field K] [NumberField K]

/-- The nonzero integral ideals of `𝓞 K` of absolute norm at most `x`. -/
noncomputable abbrev idealsLE (x : ℝ) : Finset ((Ideal (𝓞 K))⁰) :=
  normLE (fun I : (Ideal (𝓞 K))⁰ ↦ Ideal.absNorm (I : Ideal (𝓞 K))) x

variable {K}

/-- The absolute norm of a nonzero integral ideal is at least `1`, as a real number. -/
theorem one_le_absNorm_real_of_nonZeroDivisors (I : (Ideal (𝓞 K))⁰) :
    (1 : ℝ) ≤ Ideal.absNorm (I : Ideal (𝓞 K)) := by
  exact_mod_cast Ideal.absNorm_pos_of_nonZeroDivisors I

variable (K)

/-- The inclusive summatory function of a weight on the nonzero integral ideals of `𝓞 K`. -/
noncomputable abbrev idealSummatory {M : Type*} [AddCommMonoid M]
    (w : (Ideal (𝓞 K))⁰ → M) (x : ℝ) : M :=
  summatory (fun I : (Ideal (𝓞 K))⁰ ↦ Ideal.absNorm (I : Ideal (𝓞 K))) w x

/-- An ideal summatory function is the sum of its weight over the inclusive cutoff carrier. -/
theorem idealSummatory_apply {M : Type*} [AddCommMonoid M] (w : (Ideal (𝓞 K))⁰ → M) (x : ℝ) :
    idealSummatory K w x = ∑ I ∈ idealsLE K x, w I :=
  summatory_apply _ w x

/-- Below the cutoff `1` there is nothing to sum over the nonzero ideals. -/
theorem idealSummatory_eq_zero_of_lt_one {M : Type*} [AddCommMonoid M]
    (w : (Ideal (𝓞 K))⁰ → M) {x : ℝ} (hx : x < 1) :
    idealSummatory K w x = 0 :=
  summatory_eq_zero_of_lt _ one_le_absNorm_real_of_nonZeroDivisors hx w

variable {K}

variable (K)

open Classical in

/-- The ideals of absolute norm at most `x` and of absolute norm exactly `n` are the whole norm
fibre at `n`, as soon as `n` is at most `⌊x⌋₊`. -/
private theorem idealsLE_filter_absNorm_eq {n : ℕ} {x : ℝ} (hn : n ≤ ⌊x⌋₊) (hx : 0 ≤ x) :
    (idealsLE K x).filter (fun I : (Ideal (𝓞 K))⁰ ↦ Ideal.absNorm (I : Ideal (𝓞 K)) = n) =
      Ideal.absNormFiber (𝓞 K) n := by
  ext I
  simp only [Finset.mem_filter, mem_normLE, Ideal.mem_absNormFiber]
  refine ⟨fun hI ↦ hI.2, fun hI ↦ ⟨?_, hI⟩⟩
  rw [hI]
  exact (Nat.cast_le.mpr hn).trans (Nat.floor_le hx)

/-- **Regrouping an ideal summatory function by absolute norm.** The inclusive sum of a weight over
the nonzero integral ideals of absolute norm at most `x` is the sum, over the natural numbers
`n ≤ ⌊x⌋₊`, of the total mass of the weight on the norm fibre at `n`.

This is the finite form of norm regrouping: it reads a summatory function over ideals as a
partial sum of the `ArithmeticFunction` obtained from the same weight by `TauCeti.normCoeff`. -/
theorem idealSummatory_eq_sum_range_absNormFiber {M : Type*} [AddCommMonoid M]
    (w : (Ideal (𝓞 K))⁰ → M) (x : ℝ) :
    idealSummatory K w x =
      ∑ n ∈ Finset.range (⌊x⌋₊ + 1), ∑ I ∈ Ideal.absNormFiber (𝓞 K) n, w I := by
  classical
  rcases lt_or_ge x 1 with hx | hx
  · rw [idealSummatory_eq_zero_of_lt_one K w hx, Nat.floor_eq_zero.mpr hx]
    simp
  · rw [idealSummatory_apply,
      ← Finset.sum_fiberwise_of_maps_to
        (g := fun I : (Ideal (𝓞 K))⁰ ↦ Ideal.absNorm (I : Ideal (𝓞 K)))
        (t := Finset.range (⌊x⌋₊ + 1))
        (fun I hI ↦ Finset.mem_range_succ_iff.mpr (Nat.le_floor (by simpa using hI))) w]
    exact Finset.sum_congr rfl fun n hn ↦ by
      rw [idealsLE_filter_absNorm_eq K (Finset.mem_range_succ_iff.mp hn) (zero_le_one.trans hx)]

/-- **An ideal summatory function is a partial sum of norm coefficients.** The inclusive sum of
`f` over the nonzero integral ideals of absolute norm at most `x` is `∑_{n=1}^{⌊x⌋₊}` of the norm
coefficients of `f`, in the `Finset.Icc 1` form of Mathlib's `LSeries_eq_mul_integral`. -/
theorem idealSummatory_eq_sum_Icc_normCoeff (f : IdealArithmeticFunction K) (x : ℝ) :
    idealSummatory K f x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, normCoeff K f n := by
  rw [idealSummatory_eq_sum_range_absNormFiber, Nat.range_succ_eq_Icc_zero,
    ← Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le _), Finset.sum_insert (by simp),
    Ideal.absNormFiber_zero, Finset.sum_empty, zero_add, zero_add]
  exact Finset.sum_congr rfl fun n _ ↦ (normCoeff_eq_sum_absNormFiber K f n).symm

variable {K}

variable {S T : Set (HeightOneSpectrum (𝓞 K))} {x : ℝ}

end TauCeti
