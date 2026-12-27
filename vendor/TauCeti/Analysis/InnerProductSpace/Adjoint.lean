/-
Copyright (c) 2026 The Tau Ceti contributors and Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Jon Crall, Claude Opus 5
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.Analysis.InnerProductSpace.Adjoint. -/
module

public import Mathlib

public section

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

namespace ContinuousLinearEquiv

open scoped InnerProduct

/-- The adjoint of `A⁻¹` is a left inverse of the adjoint of `A`. -/
@[simp]
theorem adjoint_symm_adjoint_apply [CompleteSpace E] [CompleteSpace F]
    (A : E ≃L[𝕜] F) (x : F) :
    ContinuousLinearMap.adjoint (A.symm : F →L[𝕜] E)
      (ContinuousLinearMap.adjoint (A : E →L[𝕜] F) x) = x := by
  simp [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_id]

/-- The adjoint of a continuous linear equivalence `A`, as an equivalence whose inverse is the
adjoint of `A⁻¹`. -/
noncomputable def adjointEquiv [CompleteSpace E] [CompleteSpace F]
    (A : E ≃L[𝕜] F) : F ≃L[𝕜] E :=
  equivOfInverse' (ContinuousLinearMap.adjoint (A : E →L[𝕜] F))
    (ContinuousLinearMap.adjoint (A.symm : F →L[𝕜] E))
    (ContinuousLinearMap.ext (adjoint_symm_adjoint_apply A.symm))
    (ContinuousLinearMap.ext (adjoint_symm_adjoint_apply A))

/-- Applying the adjoint equivalence is applying the adjoint map. -/
@[simp]
theorem adjointEquiv_apply [CompleteSpace E] [CompleteSpace F]
    (A : E ≃L[𝕜] F) (x : F) :
    A.adjointEquiv x = ContinuousLinearMap.adjoint (A : E →L[𝕜] F) x := by
  rfl

end ContinuousLinearEquiv
