/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.NumberTheory.NumberField.CanonicalEmbedding.NormLeOne. -/
module

public import Mathlib

public section

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding

open scoped Pointwise

namespace TauCeti.NumberField.mixedEmbedding

variable {K : Type*} [Field K] [NumberField K]

/-- Reflecting real coordinates preserves each unit translate `u • normLeOne K` of the
norm-≤-one region. -/
@[simp]
theorem negAt_mem_unit_smul_normLeOne_iff (s : Set {w : InfinitePlace K // w.IsReal})
    (u : (𝓞 K)ˣ) (x : mixedSpace K) :
    negAt s x ∈ u • fundamentalCone.normLeOne K ↔ x ∈ u • fundamentalCone.normLeOne K := by
  simp only [Set.mem_smul_set_iff_inv_smul_mem, unitSMul_smul, fundamentalCone.mem_normLeOne,
    map_mul, norm_negAt]
  exact and_congr_left fun _ ↦ ⟨fun h ↦ fundamentalCone.mem_of_normAtPlace_eq h fun w ↦ by simp,
    fun h ↦ fundamentalCone.mem_of_normAtPlace_eq h fun w ↦ by simp⟩

end TauCeti.NumberField.mixedEmbedding
