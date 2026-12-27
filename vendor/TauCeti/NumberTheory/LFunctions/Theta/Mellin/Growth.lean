/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.NumberTheory.LFunctions.Theta.Mellin.Growth. -/
module

public import Mathlib
public import TauCeti.NumberTheory.LFunctions.Theta.Mellin.Pair
public import TauCeti.NumberTheory.LSeries.MellinGrowth

public section

noncomputable section

open Asymptotics Filter MeasureTheory NumberField NumberField.InfinitePlace
  NumberField.mixedEmbedding NumberField.Units TauCeti.NumberField.mixedEmbedding Set Real

open scoped Pointwise Topology nonZeroDivisors

namespace TauCeti.LFunctions

variable {K : Type*} [Field K] [NumberField K]

open scoped Classical in

private theorem exists_isBigO_mellinKernelFEPair_f_sub {D : Set (realSpace K)}
    (hD : IsUnitFundamentalDomain K D) (L : Submodule ℤ (mixedSpace K)) [DiscreteTopology L]
    [IsZLattice ℝ L] :
    ∃ c > 0, ∃ α : ℝ, 0 < α ∧
      (fun u ↦ (mellinKernelFEPair hD L).f u - (mellinKernelFEPair hD L).f₀) =O[atTop]
        fun u ↦ exp (-c * u ^ α) := by
  obtain ⟨c, hc, C, -, hf⟩ := exists_norm_mellinKernel_sub_mellinConstant_le_on_Ici hD L one_pos
  refine ⟨c, hc, (Module.finrank ℚ K : ℝ)⁻¹,
    inv_pos.mpr (Nat.cast_pos.mpr (Module.finrank_pos (R := ℚ) (M := K))),
    IsBigO.of_bound C ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
  simpa only [mellinKernelFEPair_f, mellinKernelFEPair_f₀,
    indicator_of_mem (mem_Ioi.mpr (zero_lt_one.trans_le hu)), Real.norm_eq_abs,
    abs_of_pos (exp_pos _)] using hf u hu

open scoped Classical in

/-- The entire part `Λ₀` of Hecke's lattice Mellin pair satisfies a global
logarithmic-exponential norm bound. -/
theorem exists_norm_mellinKernelFEPair_Λ₀_le_exp_mul_log {D : Set (realSpace K)}
    (hD : IsUnitFundamentalDomain K D) (L : Submodule ℤ (mixedSpace K)) [DiscreteTopology L]
    [IsZLattice ℝ L] :
    ∃ C > 0, ∀ s : ℂ, ‖(mellinKernelFEPair hD L).toWeakFEPair.Λ₀ s‖ ≤
      exp (C * (1 + ‖s‖) * log (2 + ‖s‖)) := by
  obtain ⟨c₁, hc₁, α₁, hα₁, hf⟩ := exists_isBigO_mellinKernelFEPair_f_sub hD L
  obtain ⟨c₂, hc₂, α₂, hα₂, hg⟩ := exists_isBigO_mellinKernelFEPair_f_sub hD.inv (mixedDual K L)
  simp only [← mellinKernelFEPair_symm hD L, FEPairWithLevel.symm_f, FEPairWithLevel.symm_f₀] at hg
  exact (mellinKernelFEPair hD L).exists_norm_toWeakFEPair_Λ₀_le_exp_mul_log
    hc₁ hα₁ hc₂ hα₂ hf hg

open scoped Classical in

/-- The pole-cleared entire completion `(mellinKernelFEPair hD L).entireΛ` satisfies a global
`exp (C (1 + ‖s‖) log (2 + ‖s‖))` norm bound. -/
theorem exists_norm_mellinKernelFEPair_entireΛ_le_exp_mul_log {D : Set (realSpace K)}
    (hD : IsUnitFundamentalDomain K D) (L : Submodule ℤ (mixedSpace K)) [DiscreteTopology L]
    [IsZLattice ℝ L] :
    ∃ C > 0, ∀ s : ℂ, ‖(mellinKernelFEPair hD L).entireΛ s‖ ≤
      exp (C * (1 + ‖s‖) * log (2 + ‖s‖)) := by
  rw [← FEPairWithLevel.toWeakFEPair_entireΛ]
  exact (mellinKernelFEPair hD L).toWeakFEPair.exists_norm_entireΛ_le_exp_mul_log_of_Λ₀
    (exists_norm_mellinKernelFEPair_Λ₀_le_exp_mul_log hD L)

open scoped Classical in

/-- `mellinKernelEntireCompletion` satisfies a global `exp (C (1 + ‖s‖) log (2 + ‖s‖))` norm
bound. -/
theorem exists_norm_mellinKernelEntireCompletion_le_exp_mul_log {D : Set (realSpace K)}
    (hD : IsUnitFundamentalDomain K D) (L : Submodule ℤ (mixedSpace K)) [DiscreteTopology L]
    [IsZLattice ℝ L] :
    ∃ C > 0, ∀ s : ℂ, ‖mellinKernelEntireCompletion hD L s‖ ≤
      exp (C * (1 + ‖s‖) * log (2 + ‖s‖)) := by
  obtain ⟨C₀, hC₀, hb⟩ := exists_norm_comp_mul_add_le_exp_mul_log
    (exists_norm_mellinKernelFEPair_entireΛ_le_exp_mul_log hD L) (1 / 2) 0
  refine ⟨C₀ + 2 * 4, by positivity, fun s ↦ ?_⟩
  have hhalf : (1 / 2 : ℂ) * s + 0 = s / 2 := by ring
  rw [mellinKernelEntireCompletion_def, norm_mul]
  have hnorm4 : ‖(4 : ℂ)‖ = 4 := by norm_num
  rw [hnorm4, ← hhalf]
  exact (mul_le_mul_of_nonneg_left (hb s) (by positivity)).trans
    (Real.mul_exp_mul_one_add_mul_log_two_add_le (by positivity) (norm_nonneg s))

end TauCeti.LFunctions
