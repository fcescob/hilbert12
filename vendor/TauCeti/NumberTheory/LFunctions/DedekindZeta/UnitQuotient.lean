/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.NumberTheory.LFunctions.DedekindZeta.UnitQuotient. -/
module

public import Mathlib
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Convergence
public import TauCeti.NumberTheory.LFunctions.DedekindZeta.PartialZeta.Basic
public import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.FundamentalCone
public import TauCeti.RingTheory.FractionalIdeal.Norm

public section

open NumberField NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
  NumberField.Units Ideal Submodule TauCeti.GlobalNumberFields

open scoped nonZeroDivisors

namespace TauCeti.LFunctions

variable {K : Type*} [Field K] [NumberField K]

/-- **The Dirichlet series of a trivial-modulus ray class as a sum over its ideal class.** For
`Re s > 1`, the Dirichlet series of a class `c` of the trivial modulus is the sum of `N(𝔟)^(-s)`
over the nonzero integral ideals `𝔟` with `ClassGroup.mk0 𝔟 = oneEquivClassGroup c`. -/
theorem LSeries_rayClassCoeff_one_eq_tsum_oneEquivClassGroup (c : RayClassGroup (Modulus.one K))
    {s : ℂ} (hs : 1 < s.re) :
    LSeries (normCoeff K (rayClassCoeff (Modulus.one K) c)) s =
      ∑' 𝔟 : {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = oneEquivClassGroup c},
        (absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s) := by
  classical
  rw [LSeries_normCoeff K (summable_idealTerm_of_bounded_of_one_lt_re
    (norm_rayClassCoeff_le_one (Modulus.one K) c) hs)]
  refine Eq.symm ((tsum_subtype {𝔟 : (Ideal (𝓞 K))⁰ |
    ClassGroup.mk0 𝔟 = oneEquivClassGroup c}
      fun 𝔟 ↦ (absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s)).trans (tsum_congr fun 𝔟 ↦ ?_))
  have hcop : (Modulus.one K).IsCoprimeTo (𝔟 : Ideal (𝓞 K)) :=
    Modulus.mem_integralIdealsPrimeTo.mp <| by
      rw [← integralIdealsPrimeToOneEquiv_symm_apply_coe 𝔟]
      exact (integralIdealsPrimeToOneEquiv.symm 𝔟).property
  have hclass : idealClass (Modulus.one K) ⟨𝔟, Modulus.mem_integralIdealsPrimeTo.mpr hcop⟩ = c ↔
      ClassGroup.mk0 𝔟 = oneEquivClassGroup c := by
    rw [← oneEquivClassGroup.apply_eq_iff_eq, oneEquivClassGroup_idealClass]
    have heq : (⟨𝔟, Modulus.mem_integralIdealsPrimeTo.mpr hcop⟩ :
        integralIdealsPrimeTo (Modulus.one K)) = integralIdealsPrimeToOneEquiv.symm 𝔟 :=
      Subtype.ext (integralIdealsPrimeToOneEquiv_symm_apply_coe 𝔟).symm
    rw [heq, Equiv.apply_symm_apply]
  rw [idealTerm_def, rayClassCoeff_apply_of_isCoprimeTo c hcop, Set.indicator_apply]
  by_cases h : ClassGroup.mk0 𝔟 = oneEquivClassGroup c
  · simp [hclass.mpr h, h, Complex.cpow_neg]
  · simp [mt hclass.mp h, h]

end TauCeti.LFunctions
