/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.Analysis.Normed.Ring.InfiniteProd.Basic. -/
module

public import Mathlib

public section

open Filter

open scoped BigOperators Topology

namespace Finset

section SeminormedCommRing

variable {ι R : Type*} [SeminormedCommRing R]

/-- **Sharp finite-product majorant.** For every finite family in a seminormed commutative ring,
`‖∏ i ∈ s, (1 + u i) - 1‖ ≤ ∏ i ∈ s, (1 + ‖u i‖) - 1`, with no condition on `‖1‖` and no
nonvanishing assumption on the factors. -/
theorem norm_prod_one_add_sub_one_le_prod_one_add_norm_sub_one (s : Finset ι) (u : ι → R) :
    ‖∏ i ∈ s, (1 + u i) - 1‖ ≤ ∏ i ∈ s, (1 + ‖u i‖) - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hstep :
        (1 + u a) * ∏ i ∈ s, (1 + u i) - 1 =
          (∏ i ∈ s, (1 + u i) - 1) + u a * (∏ i ∈ s, (1 + u i) - 1) + u a := by ring
    rw [Finset.prod_insert ha, Finset.prod_insert ha, hstep]
    calc ‖(∏ i ∈ s, (1 + u i) - 1) + u a * (∏ i ∈ s, (1 + u i) - 1) + u a‖
        ≤ ‖∏ i ∈ s, (1 + u i) - 1‖ + ‖u a * (∏ i ∈ s, (1 + u i) - 1)‖ + ‖u a‖ :=
          norm_add₃_le
      _ ≤ (∏ i ∈ s, (1 + ‖u i‖) - 1) + ‖u a‖ * (∏ i ∈ s, (1 + ‖u i‖) - 1) + ‖u a‖ := by
          gcongr
          exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg _))
      _ = (1 + ‖u a‖) * (∏ i ∈ s, (1 + ‖u i‖)) - 1 := by ring

/-- In a seminormed commutative ring with `‖1‖ = 1`,
`‖∏ i ∈ s, (1 + u i)‖ ≤ ∏ i ∈ s, (1 + ‖u i‖)`. -/
theorem norm_prod_one_add_le_prod_one_add_norm [NormOneClass R] (s : Finset ι) (u : ι → R) :
    ‖∏ i ∈ s, (1 + u i)‖ ≤ ∏ i ∈ s, (1 + ‖u i‖) := by
  have h := s.norm_prod_one_add_sub_one_le_prod_one_add_norm_sub_one u
  have h1 := norm_le_norm_sub_add (∏ i ∈ s, (1 + u i)) 1
  rw [norm_one] at h1
  linarith

end SeminormedCommRing

end Finset

namespace TauCeti

section NormedCommRing

variable {ι R : Type*} [NormedCommRing R] [NormOneClass R]

/-- In a normed commutative ring, `‖∏' i, (1 + f i) - 1‖ ≤ exp (∑' i, ‖f i‖) - 1` whenever the
norms `‖f i‖` are summable. -/
theorem norm_tprod_one_add_sub_one_le {f : ι → R} (hf : Summable fun i ↦ ‖f i‖) :
    ‖∏' i, (1 + f i) - 1‖ ≤ Real.exp (∑' i, ‖f i‖) - 1 := by
  by_cases h : Multipliable fun i ↦ 1 + f i
  · refine le_of_tendsto' ((h.hasProd.sub_const 1).norm) fun s ↦ ?_
    exact (s.norm_prod_one_add_sub_one_le f).trans <| sub_le_sub_right
      (Real.exp_le_exp.2 (hf.sum_le_tsum s fun _ _ ↦ norm_nonneg _)) 1
  · rw [tprod_eq_one_of_not_multipliable h, sub_self, norm_zero, sub_nonneg]
    exact Real.one_le_exp (tsum_nonneg fun _ ↦ norm_nonneg _)

/-- In a complete normed commutative ring with multiplicative norm, an absolutely convergent
product `∏' i, (1 + f i)` vanishes if and only if one of its factors vanishes. -/
theorem tprod_one_add_eq_zero_iff [CompleteSpace R] [NormMulClass R] {f : ι → R}
    (hf : Summable fun i ↦ ‖f i‖) :
    (∏' i, (1 + f i)) = 0 ↔ ∃ i, 1 + f i = 0 := by
  refine ⟨fun h ↦ ?_, tprod_of_exists_eq_zero⟩
  by_contra! hne
  exact tprod_one_add_ne_zero_of_summable hne hf h

/-- In a complete normed commutative ring, any absolutely convergent product `∏' i, (1 + f i)`
splits into the finite product over `t : Finset ι` times the complementary infinite product over
`{i // i ∉ t}`, even when factors in `t` vanish. -/
theorem prod_mul_tprod_compl_one_add [CompleteSpace R] {f : ι → R}
    (hf : Summable fun i ↦ ‖f i‖) (t : Finset ι) :
    (∏ i ∈ t, (1 + f i)) * (∏' i : {i // i ∉ t}, (1 + f i)) = ∏' i, (1 + f i) := by
  have hs : Multipliable (fun i : (t : Set ι) ↦ 1 + f i) := (hasProd_fintype _).multipliable
  have hsc : Multipliable (fun i : ↑(t : Set ι)ᶜ ↦ 1 + f i) :=
    multipliable_one_add_of_summable (hf.subtype _)
  have hmul := hs.tprod_mul_tprod_compl (s := (t : Set ι)) (f := fun i ↦ 1 + f i) hsc
  rw [t.tprod_subtype' fun i ↦ 1 + f i] at hmul
  have heq : (∏' i : ↑(t : Set ι)ᶜ, (1 + f i)) = ∏' i : {i // i ∉ t}, (1 + f i) :=
    (Equiv.subtypeEquivRight (p := (· ∈ (t : Set ι)ᶜ)) (q := (· ∉ t)) fun i ↦ by simp).tprod_eq
      fun i ↦ 1 + f i
  rwa [heq] at hmul

end NormedCommRing

end TauCeti
