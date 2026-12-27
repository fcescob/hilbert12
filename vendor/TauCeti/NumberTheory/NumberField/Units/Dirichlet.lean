/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.NumberTheory.NumberField.Units.Dirichlet. -/
module

public import Mathlib

public section

open scoped NumberField

open Module NumberField NumberField.Units

namespace NumberField

variable (F : Type*) [Field F] [NumberField F]

namespace Units

variable (K : Type*) [Field K] [NumberField K]

/-- **The unit rank, the complex places and one exhaust the degree.** Dirichlet's rank is
`#(InfinitePlace K) - 1` while the degree is `r₁ + 2 * r₂`, so restoring the complex places and
the one place the rank drops recovers `finrank ℚ K`.

Stated as an addition rather than as `rank K + nrComplexPlaces K = finrank ℚ K - 1`: the
subtraction on `ℕ` is truncated, and the additive form needs no positivity side condition. -/
theorem rank_add_nrComplexPlaces_add_one :
    rank K + InfinitePlace.nrComplexPlaces K + 1 = finrank ℚ K := by
  have h₁ := InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces K
  have h₂ := InfinitePlace.card_add_two_mul_card_eq_rank K
  -- `rank` is a truncated subtraction, so the count of places must be known to be positive.
  have h₃ : 0 < Fintype.card (InfinitePlace K) := Fintype.card_pos
  simp only [rank]
  omega

variable {K}

/-- A product of integral powers of the fundamental system is a torsion unit only when all the
exponents vanish: the uniqueness half of `NumberField.Units.exist_unique_eq_mul_prod`. -/
theorem prod_fundSystem_zpow_mem_torsion_iff {e : Fin (rank K) → ℤ} :
    ∏ i, fundSystem K i ^ e i ∈ torsion K ↔ e = 0 := by
  refine ⟨fun he ↦ ?_, fun he ↦ by simp [he, one_mem]⟩
  obtain ⟨_, -, huniq⟩ := exist_unique_eq_mul_prod K (∏ i, fundSystem K i ^ e i)
  exact (congrArg Prod.snd ((huniq (⟨_, he⟩, 0) (by simp)).trans
    (huniq (1, e) (by simp)).symm)).symm

end Units

end NumberField
