/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.Algebra.Module.ZLattice.Integral. -/
module

public import Mathlib
public import TauCeti.Algebra.Module.ZLattice.Dual

public section

open Submodule

open scoped RealInnerProductSpace

namespace ZLattice

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

variable [InnerProductSpace ℝ E] [InnerProductSpace ℝ F]

/-- A lattice is integral if it is contained in its dual, that is, if the inner product of any
two of its vectors is an integer (`isIntegral_iff`). -/
def IsIntegral (L : Submodule ℤ E) : Prop :=
  L ≤ dual L

theorem isIntegral_iff_le_dual {L : Submodule ℤ E} : IsIntegral L ↔ L ≤ dual L :=
  Iff.rfl

/-- A lattice is integral exactly when the inner product of any two of its vectors is an
integer. -/
theorem isIntegral_iff {L : Submodule ℤ E} :
    IsIntegral L ↔ ∀ x ∈ L, ∀ y ∈ L, ∃ m : ℤ, ⟪x, y⟫ = m := by
  exact ⟨fun h x hx ↦ mem_dual.mp (h hx), fun h _ hx ↦ mem_dual.mpr (h _ hx)⟩

/-- An integral lattice is discrete. -/
theorem IsIntegral.discreteTopology {L : Submodule ℤ E} (h : IsIntegral L) :
    DiscreteTopology L := by
  -- Nonzero vectors have a positive integer squared norm, hence norm at least one.
  refine discreteTopology_of_isOpen_singleton_zero ?_
  rw [Metric.isOpen_singleton_iff]
  refine ⟨1, one_pos, fun x hx ↦ ?_⟩
  have hx1 : ‖(x : E)‖ < 1 := by simpa using hx
  by_contra hx0
  obtain ⟨m, hm⟩ := isIntegral_iff.1 h x.val x.property x.val x.property
  rw [real_inner_self_eq_norm_sq] at hm
  have hpos : (0 : ℝ) < ‖(x : E)‖ := norm_pos_iff.2 fun h0 ↦ hx0 (Subtype.ext h0)
  have hm0 : (0 : ℤ) < m := by exact_mod_cast hm ▸ pow_pos hpos 2
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm0
  nlinarith

/-- A lattice is unimodular if it is equal to its dual. -/
def IsUnimodular (L : Submodule ℤ E) : Prop :=
  L = dual L

theorem isUnimodular_iff_eq_dual {L : Submodule ℤ E} : IsUnimodular L ↔ L = dual L :=
  Iff.rfl

theorem IsUnimodular.dual_eq {L : Submodule ℤ E} (h : IsUnimodular L) : dual L = L :=
  h.symm

/-- A unimodular lattice is integral. -/
theorem IsUnimodular.isIntegral {L : Submodule ℤ E} (h : IsUnimodular L) : IsIntegral L :=
  h.le

/-- A unimodular lattice in a finite-dimensional real inner product space spans the space over
`ℝ`; in particular it is a full lattice. -/
theorem IsUnimodular.span_eq_top [FiniteDimensional ℝ E] {L : Submodule ℤ E} (h : IsUnimodular L) :
    span ℝ (L : Set E) = ⊤ := by
  -- A nonzero vector `v` orthogonal to `L` lies in `L = L^∨`, and so do all its real multiples,
  -- including one of squared norm `1 / 2`, which is not an integer.
  by_contra hne
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (mt Submodule.orthogonal_eq_bot_iff.1 hne)
  have hmem (t : ℝ) : t • v ∈ L := by
    rw [← h.dual_eq, mem_dual]
    refine fun y hy ↦ ⟨0, ?_⟩
    rw [real_inner_smul_left, real_inner_comm,
      Submodule.inner_right_of_mem_orthogonal (subset_span hy) hv]
    simp
  obtain ⟨m, hm⟩ := isIntegral_iff.1 h.isIntegral _ (hmem (1 / (√2 * ‖v‖))) _
    (hmem (1 / (√2 * ‖v‖)))
  rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq] at hm
  have h2 : (1 / (√2 * ‖v‖)) * ((1 / (√2 * ‖v‖)) * ‖v‖ ^ 2) = 1 / 2 := by
    field_simp
    rw [Real.sq_sqrt (by norm_num)]
  rw [h2] at hm
  have h3 : (2 : ℝ) * m = 1 := by linarith
  have h4 : (2 : ℤ) * m = 1 := by exact_mod_cast h3
  omega

/-- The `ℤ`-span of an orthonormal basis is unimodular. -/
theorem isUnimodular_span_orthonormalBasis {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) : IsUnimodular (span ℤ (Set.range b)) :=
  (dual_span_orthonormalBasis b).symm

variable (L : Submodule ℤ E) (e : F ≃ₗᵢ[ℝ] E)

end ZLattice
