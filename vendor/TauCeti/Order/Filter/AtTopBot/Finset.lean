/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.Order.Filter.AtTopBot.Finset. -/
module

public import Mathlib

public section

open Filter

namespace TauCeti

/-- Filling each fiber of a finite subset of the base gives finite subsets of the sigma type
that are cofinal: every finite subset of `Σ i, κ i` is eventually contained in them. -/
theorem tendsto_finset_sigma_univ_atTop {ι : Type*} {κ : ι → Type*} [∀ i, Fintype (κ i)] :
    Tendsto (fun s : Finset ι ↦ s.sigma fun i ↦ (Finset.univ : Finset (κ i))) atTop atTop := by
  classical
  refine tendsto_atTop_atTop.2 fun t ↦ ⟨t.image Sigma.fst, fun s hs p hp ↦ ?_⟩
  exact Finset.mem_sigma.2 ⟨hs (Finset.mem_image_of_mem _ hp), Finset.mem_univ _⟩

end TauCeti
