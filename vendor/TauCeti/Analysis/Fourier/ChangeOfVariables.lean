/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.Analysis.Fourier.ChangeOfVariables. -/
module

public import Mathlib
public import TauCeti.Analysis.InnerProductSpace.Adjoint
public import TauCeti.MeasureTheory.Integral.Bochner.Affine

public section

open MeasureTheory Module

open scoped ENNReal FourierTransform RealInnerProductSpace Real Pointwise

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Fourier change of variables under a real linear automorphism. The frequency transforms by
the adjoint of the inverse, and the scalar is the inverse absolute determinant. -/
theorem _root_.ContinuousLinearEquiv.fourier_comp (A : E ≃L[ℝ] E) (f : E → F) (y : E) :
    𝓕 (f ∘ A) y = |A.toLinearEquiv.toLinearMap.det|⁻¹ •
      𝓕 f (ContinuousLinearMap.adjoint (A.symm : E →L[ℝ] E) y) := by
  have hinner (x : E) :
      ⟪A x, ContinuousLinearMap.adjoint (A.symm : E →L[ℝ] E) y⟫ = ⟪x, y⟫ := by
    simp [ContinuousLinearMap.adjoint_inner_right]
  simp only [Real.fourier_eq, Function.comp_apply]
  simp_rw [← hinner]
  have h := Measure.integral_comp_linearMap volume
    (fun x ↦ 𝐞 (-⟪x, ContinuousLinearMap.adjoint (A.symm : E →L[ℝ] E) y⟫) • f x)
    A.toLinearEquiv.toLinearMap
  simpa only [LinearEquiv.coe_toLinearMap, ContinuousLinearEquiv.coe_toLinearEquiv] using h

end TauCeti
