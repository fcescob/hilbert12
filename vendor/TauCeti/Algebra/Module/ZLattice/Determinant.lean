/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.Algebra.Module.ZLattice.Determinant. -/
module

public import Mathlib
public import TauCeti.Algebra.Module.ZLattice.Covolume
public import TauCeti.Algebra.Module.ZLattice.Integral

public section

open Module Submodule MeasureTheory

namespace ZLattice

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

section Determinant

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The determinant of a lattice `L`: the square of its covolume. For a full lattice it is the Gram
determinant of any `ℤ`-basis of `L` (`det_eq_det_gram`), and for an integral lattice it is the
order of the discriminant group (`IsIntegral.det_eq_card_discriminantGroup`). -/
noncomputable def det (L : Submodule ℤ E) : ℝ :=
  covolume L ^ 2

/-- The determinant of a lattice is the square of its covolume. -/
theorem det_def (L : Submodule ℤ E) : det L = covolume L ^ 2 :=
  (rfl)

variable (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]

/-- The determinant of a full lattice is positive. -/
theorem det_pos : 0 < det L :=
  pow_pos (covolume_pos L volume) 2

/-- The determinant of the dual of a full lattice is the inverse of its determinant. -/
@[simp]
theorem det_dual : det (dual L) = (det L)⁻¹ := by
  rw [det_def, det_def, covolume_dual, inv_pow]

variable {L}

omit [DiscreteTopology L] [IsZLattice ℝ L] in

/-- A unimodular lattice has covolume one. -/
theorem IsUnimodular.covolume_eq_one (h : IsUnimodular L) : covolume L = 1 := by
  have := h.isIntegral.discreteTopology
  have : IsZLattice ℝ L := ⟨h.span_eq_top⟩
  have hdet : det L * det L = 1 := by
    conv_lhs => enter [1]; rw [isUnimodular_iff_eq_dual.mp h, det_dual]
    exact inv_mul_cancel₀ (det_pos L).ne'
  rwa [← sq, pow_eq_one_iff_of_nonneg (det_pos L).le two_ne_zero, det_def,
    pow_eq_one_iff_of_nonneg (covolume_pos L volume).le two_ne_zero] at hdet

end Determinant

end ZLattice
