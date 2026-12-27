/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.NumberTheory.ArithmeticDirichletSeries.Regroup. -/
module

public import Mathlib
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Weight

public section

namespace TauCeti

open scoped nonZeroDivisors NumberField ComplexOrder

variable (K : Type*) [Field K] [NumberField K]

/-- The term of the ideal-indexed Dirichlet series of `f` at the nonzero integral ideal `I`: the
value `f I` divided by the `s`-th complex power of the absolute norm of `I`. The zero ideal is
absent from the carrier `(Ideal (𝓞 K))⁰`, so no `n = 0` convention is needed here, in contrast
with Mathlib's `LSeries.term`. -/
noncomputable def idealTerm (f : IdealArithmeticFunction K) (s : ℂ) (I : (Ideal (𝓞 K))⁰) : ℂ :=
  f I / (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ s

/-- Defining equation of `TauCeti.idealTerm`. -/
theorem idealTerm_def (f : IdealArithmeticFunction K) (s : ℂ) (I : (Ideal (𝓞 K))⁰) :
    idealTerm K f s I = f I / (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ s :=
  (rfl)

/-- The absolute value of an ideal term depends on `s` only through its real part. -/
@[simp]
theorem norm_idealTerm (f : IdealArithmeticFunction K) (s : ℂ) (I : (Ideal (𝓞 K))⁰) :
    ‖idealTerm K f s I‖ = ‖f I‖ / (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ s.re := by
  rw [idealTerm_def, norm_div,
    Complex.norm_natCast_cpow_of_pos (Ideal.absNorm_pos_of_nonZeroDivisors I)]

/-- Ideal terms decrease in absolute value as the real part of `s` grows, because every nonzero
integral ideal has absolute norm at least one. -/
theorem norm_idealTerm_le_of_re_le_re (f : IdealArithmeticFunction K) {s s' : ℂ}
    (h : s.re ≤ s'.re) (I : (Ideal (𝓞 K))⁰) :
    ‖idealTerm K f s' I‖ ≤ ‖idealTerm K f s I‖ := by
  have h₁ : (1 : ℝ) ≤ (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) := by
    exact_mod_cast Ideal.absNorm_pos_of_nonZeroDivisors I
  have _ : (0 : ℝ) < (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ s.re :=
    Real.rpow_pos_of_pos (by linarith) _
  simp only [norm_idealTerm]
  gcongr

/-- Absolute convergence of the ideal-indexed series propagates to the right. -/
theorem summable_idealTerm_of_re_le_re {f : IdealArithmeticFunction K} {s s' : ℂ}
    (h : s.re ≤ s'.re) (hf : Summable (idealTerm K f s)) : Summable (idealTerm K f s') := by
  rw [← summable_norm_iff] at hf ⊢
  exact hf.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_idealTerm_le_of_re_le_re K f h)

/-- Absolute convergence of the ideal-indexed series depends on `s` only through its real part. -/
theorem summable_idealTerm_iff_of_re_eq_re {f : IdealArithmeticFunction K} {s s' : ℂ}
    (h : s.re = s'.re) : Summable (idealTerm K f s) ↔ Summable (idealTerm K f s') :=
  ⟨summable_idealTerm_of_re_le_re K h.le, summable_idealTerm_of_re_le_re K h.ge⟩

/-- The `n`-th term of the regrouped `LSeries` is the finite sum of the ideal terms over the
absolute-norm fibre of `n`. -/
theorem term_normCoeff_eq_sum_absNormFiber (f : IdealArithmeticFunction K) (s : ℂ) (n : ℕ) :
    LSeries.term (normCoeff K f) s n = ∑ I ∈ Ideal.absNormFiber (𝓞 K) n, idealTerm K f s I := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [LSeries.term_of_ne_zero hn, normCoeff_eq_sum_absNormFiber, Finset.sum_div]
  refine Finset.sum_congr rfl fun I hI ↦ ?_
  rw [idealTerm_def, Ideal.mem_absNormFiber.mp hI]

/-- The regrouped `LSeries` terms as the fibrewise sums of the ideal terms along the absolute
norm. This is the form consumed by `HasSum.tsum_fiberwise`; `term_normCoeff_eq_sum_absNormFiber` is
the usable finite-fibre formula. -/
private theorem term_normCoeff (f : IdealArithmeticFunction K) (s : ℂ) :
    LSeries.term (normCoeff K f) s = fun n ↦
      ∑' I : (fun I : (Ideal (𝓞 K))⁰ ↦ Ideal.absNorm (I : Ideal (𝓞 K))) ⁻¹' {n},
        idealTerm K f s I := by
  funext n
  rw [← Ideal.coe_absNormFiber, Finset.tsum_subtype' (Ideal.absNormFiber (𝓞 K) n) (idealTerm K f s)]
  exact term_normCoeff_eq_sum_absNormFiber K f s n

/-- **Regrouping by absolute norm.** If the Dirichlet series indexed by the nonzero integral ideals
converges absolutely at `s` with sum `L`, then the Mathlib `LSeries` of the regrouped coefficients
`TauCeti.normCoeff f` converges absolutely at `s` with the same sum.

Absolute convergence of the ideal-indexed series is the hypothesis `HasSum`, which for a
complex-valued family is unconditional. No hypothesis on the individual ideal summands is needed;
compare `TauCeti.summable_idealTerm_of_nonneg` for the converse, which does need one. -/
theorem regroupByNorm {f : IdealArithmeticFunction K} {s L : ℂ} (h : HasSum (idealTerm K f s) L) :
    LSeriesHasSum (normCoeff K f) s L := by
  simpa only [LSeriesHasSum, term_normCoeff] using
    h.tsum_fiberwise fun I : (Ideal (𝓞 K))⁰ ↦ Ideal.absNorm (I : Ideal (𝓞 K))

/-- Absolute convergence of the ideal-indexed Dirichlet series implies that of the regrouped
`LSeries`. -/
theorem LSeriesSummable_normCoeff {f : IdealArithmeticFunction K} {s : ℂ}
    (h : Summable (idealTerm K f s)) : LSeriesSummable (normCoeff K f) s :=
  LSeriesHasSum.LSeriesSummable (regroupByNorm K h.hasSum)

/-- Where the ideal-indexed Dirichlet series converges absolutely, the regrouped `LSeries` has the
same value. -/
theorem LSeries_normCoeff {f : IdealArithmeticFunction K} {s : ℂ}
    (h : Summable (idealTerm K f s)) :
    LSeries (normCoeff K f) s = ∑' I, idealTerm K f s I :=
  LSeriesHasSum.LSeries_eq (regroupByNorm K h.hasSum)

/-- In the absence of cancellation inside norm fibres, the sum over an absolute-norm fibre of the
absolute values of the ideal terms at a real `x` is the absolute value of the corresponding
`LSeries` term. This is the step of the converse regrouping that cancellation destroys. -/
private theorem tsum_norm_idealTerm_fiber (f : IdealArithmeticFunction K)
    (hf : ∀ n, ‖normCoeff K f n‖ = ∑ I ∈ Ideal.absNormFiber (𝓞 K) n, ‖f I‖) (x : ℝ) (n : ℕ) :
    ∑' I : (fun I : (Ideal (𝓞 K))⁰ ↦ Ideal.absNorm (I : Ideal (𝓞 K))) ⁻¹' {n},
        ‖idealTerm K f x I‖ = ‖LSeries.term (normCoeff K f) x n‖ := by
  rw [← Ideal.coe_absNormFiber,
    Finset.tsum_subtype' (Ideal.absNormFiber (𝓞 K) n) fun I ↦ ‖idealTerm K f x I‖]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [LSeries.term_of_ne_zero hn, norm_div,
    Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), hf n, Finset.sum_div]
  refine Finset.sum_congr rfl fun I hI ↦ ?_
  rw [norm_idealTerm, Ideal.mem_absNormFiber.mp hI]

/-- **The converse regrouping, in the absence of cancellation inside norm fibres.** If the
absolute value of every grouped coefficient is the sum of the absolute values of `f` over the
corresponding fibre — that is, if adding up a fibre loses no absolute value — then absolute
convergence of the regrouped `LSeries` implies absolute convergence of the ideal-indexed series.

This is the hypothesis the proof actually uses: it holds for a nonnegative `f`, by
`TauCeti.norm_normCoeff_eq_sum_norm_of_nonneg`, but equally for a uniformly negative one or, more
generally, whenever the values of `f` over each fibre share a common phase. Nonnegativity of the
*grouped* coefficients `TauCeti.normCoeff f` does not suffice; see
`TauCeti.exists_forall_normCoeff_nonneg_not_forall_nonneg`. -/
theorem summable_idealTerm_of_norm_normCoeff_eq_sum_norm (f : IdealArithmeticFunction K)
    (hf : ∀ n, ‖normCoeff K f n‖ = ∑ I ∈ Ideal.absNormFiber (𝓞 K) n, ‖f I‖) {s : ℂ}
    (h : LSeriesSummable (normCoeff K f) s) : Summable (idealTerm K f s) := by
  rw [summable_idealTerm_iff_of_re_eq_re K (s' := (s.re : ℂ)) (by simp)]
  replace h : LSeriesSummable (normCoeff K f) (s.re : ℂ) := h.of_re_le_re (by simp)
  refine Summable.of_norm ?_
  rw [summable_partition (f := fun I ↦ ‖idealTerm K f (s.re : ℂ) I‖) (fun _ ↦ norm_nonneg _)
    (s := fun n ↦ (fun I : (Ideal (𝓞 K))⁰ ↦ Ideal.absNorm (I : Ideal (𝓞 K))) ⁻¹' {n})
    fun I ↦ ⟨Ideal.absNorm (I : Ideal (𝓞 K)), rfl, fun _ hn ↦ hn.symm⟩]
  refine ⟨fun n ↦ ?_, ?_⟩
  · have : Finite ((fun I : (Ideal (𝓞 K))⁰ ↦ Ideal.absNorm (I : Ideal (𝓞 K))) ⁻¹' {n}) :=
      (Ideal.finite_absNormFiber (𝓞 K) n).to_subtype
    exact Summable.of_finite
  · exact (summable_norm_iff.mpr h).congr fun n ↦
      (tsum_norm_idealTerm_fiber K f hf s.re n).symm

/-- **The converse regrouping, under nonnegativity of every ideal summand.** If every value of `f`
is a nonnegative real number, then absolute convergence of the regrouped `LSeries` implies absolute
convergence of the ideal-indexed series.

This is the special case of `TauCeti.summable_idealTerm_of_norm_normCoeff_eq_sum_norm` in which
nonnegativity rules out cancellation. Nonnegativity of the *grouped* coefficients
`TauCeti.normCoeff f` does not suffice; see
`TauCeti.exists_forall_normCoeff_nonneg_not_forall_nonneg`. -/
theorem summable_idealTerm_of_nonneg (f : IdealArithmeticFunction K) (hf : ∀ I, 0 ≤ f I) {s : ℂ}
    (h : LSeriesSummable (normCoeff K f) s) : Summable (idealTerm K f s) :=
  summable_idealTerm_of_norm_normCoeff_eq_sum_norm K f
    (norm_normCoeff_eq_sum_norm_of_nonneg K f hf) h

end TauCeti
