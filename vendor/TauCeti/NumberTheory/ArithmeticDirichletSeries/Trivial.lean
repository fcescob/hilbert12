/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.NumberTheory.ArithmeticDirichletSeries.Trivial. -/
module

public import Mathlib
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Counting

public section

namespace TauCeti

open scoped nonZeroDivisors NumberField

variable (K : Type*) [Field K] [NumberField K]

/-- The coefficient used in Mathlib's definition of the Dedekind zeta function: the number of
integral ideals of absolute norm `n`.

Unlike an `ArithmeticFunction`, this function has value `1` at zero, contributed by the zero
ideal. -/
noncomputable def dedekindZetaCoeff (n : ℕ) : ℕ :=
  Nat.card {I : _root_.Ideal (𝓞 K) // _root_.Ideal.absNorm I = n}

/-- The Dedekind zeta function is the `LSeries` of `dedekindZetaCoeff`. -/
theorem dedekindZeta_eq_LSeries_dedekindZetaCoeff (s : ℂ) :
    NumberField.dedekindZeta K s = LSeries (fun n ↦ (dedekindZetaCoeff K n : ℂ)) s := by
  simp [NumberField.dedekindZeta, dedekindZetaCoeff]

private def normFiberSubtypeEquiv {n : ℕ} (hn : n ≠ 0) :
    {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) = n} ≃
      {I : Ideal (𝓞 K) // Ideal.absNorm I = n} where
  toFun I := ⟨I.val, I.property⟩
  invFun I :=
    ⟨⟨I.val, by
      rw [← Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors]
      exact fun hzero ↦ hn (I.property.symm.trans hzero)⟩, I.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Away from zero, the cardinality of the finite nonzero-ideal norm fibre is the corresponding
Dedekind zeta coefficient. -/
theorem card_absNormFiber_eq_dedekindZetaCoeff {n : ℕ} (hn : n ≠ 0) :
    (Ideal.absNormFiber (𝓞 K) n).card = dedekindZetaCoeff K n := by
  rw [← Nat.card_eq_finsetCard, dedekindZetaCoeff]
  exact Nat.card_congr <|
    (Equiv.subtypeEquivRight fun I ↦ Ideal.mem_absNormFiber).trans
      (normFiberSubtypeEquiv K hn)

/-- The trivial ideal arithmetic function regroups to the Dedekind zeta coefficients away from
zero.  At zero its norm coefficient is forced to vanish by the `ArithmeticFunction` carrier. -/
@[simp]
theorem normCoeff_one_apply (n : ℕ) :
    normCoeff K (1 : IdealArithmeticFunction K) n =
      if n = 0 then 0 else dedekindZetaCoeff K n := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [ite_eq_right hn, normCoeff_eq_sum_absNormFiber]
    simp [card_absNormFiber_eq_dedekindZetaCoeff K hn]

/-- The number of nonzero ideals of norm at most `x` is the partial sum of the coefficients
`dedekindZetaCoeff K n` over `1 ≤ n ≤ x`. -/
theorem card_idealsLE_eq_sum_Icc_dedekindZetaCoeff (x : ℝ) :
    (idealsLE K x).card = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, dedekindZetaCoeff K n := by
  have h := idealSummatory_eq_sum_Icc_normCoeff K (1 : IdealArithmeticFunction K) x
  rw [idealSummatory_apply] at h
  simp only [Pi.one_apply, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  have hcast : ((idealsLE K x).card : ℂ) =
      ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, dedekindZetaCoeff K n : ℕ) : ℂ) := by
    rw [h, Nat.cast_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [normCoeff_one_apply, ite_eq_right (Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp hn).1)]
  exact_mod_cast hcast

/-- Regrouping the trivial ideal weight gives Mathlib's Dedekind zeta function. -/
theorem dedekindZeta_eq_LSeries_normCoeff_one (s : ℂ) :
    NumberField.dedekindZeta K s = LSeries (normCoeff K (1 : IdealArithmeticFunction K)) s := by
  rw [dedekindZeta_eq_LSeries_dedekindZetaCoeff]
  apply LSeries_congr
  intro n hn
  rw [normCoeff_one_apply, ite_eq_right hn]

end TauCeti
