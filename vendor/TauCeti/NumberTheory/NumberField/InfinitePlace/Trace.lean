/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.NumberTheory.NumberField.InfinitePlace.Trace. -/
module

public import Mathlib
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic

public section

open Finset NumberField NumberField.InfinitePlace

namespace TauCeti.NumberField

variable {K : Type*} [Field K]

section

variable [NumberField K]

/-- The trace of a number field over `ℚ` is the sum of its images under the complex
embeddings. -/
theorem algebraMap_trace_eq_sum_embeddings (x : K) :
    algebraMap ℚ ℂ (Algebra.trace ℚ K x) = ∑ φ : K →+* ℂ, φ x := by
  rw [trace_eq_sum_embeddings (E := ℂ)]
  exact (Fintype.sum_equiv (RingHom.equivRatAlgHom K ℂ) _ _ fun _ ↦ rfl).symm

/-- **The trace as a sum over the complex embeddings**: `∑_σ Re (σ x)` is the trace `Tr_{K/ℚ} x`,
the real part of `algebraMap_trace_eq_sum_embeddings`. -/
theorem sum_re_embeddings_eq_trace (x : K) :
    ∑ σ : K →+* ℂ, (σ x).re = Algebra.trace ℚ K x := by
  have h := congr(Complex.re $(algebraMap_trace_eq_sum_embeddings x))
  rw [Complex.re_sum, eq_ratCast, Complex.ratCast_re] at h
  exact h.symm

namespace InfinitePlace

open scoped Classical in

/-- **The trace as a sum over the infinite places**: `∑_w mult w * Re (w.embedding x)` is the
trace `Tr_{K/ℚ} x`, where a real place counts once and a complex place twice. -/
theorem sum_mult_mul_re_embedding_eq_trace (x : K) :
    ∑ w : InfinitePlace K, (mult w : ℝ) * (w.embedding x).re = Algebra.trace ℚ K x := by
  rw [← sum_re_embeddings_eq_trace, ← Finset.sum_fiberwise univ InfinitePlace.mk]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  -- The embeddings above `w` are `w.embedding` and its conjugate, which have the same real part.
  have hφ (φ) (hφ : φ ∈ ({φ | InfinitePlace.mk φ = w} : Finset _)) :
      (φ x).re = (w.embedding x).re := by
    rw [← (mem_filter.mp hφ).2]
    rcases embedding_mk_eq φ with h | h <;> simp [h]
  rw [Finset.sum_congr rfl hφ, Finset.sum_const, card_filter_mk_eq, nsmul_eq_mul]

end InfinitePlace

end

end TauCeti.NumberField
