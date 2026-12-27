/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.Analysis.Calculus.FDeriv.ConstantDirection. -/
module

public import Mathlib

public section

namespace TauCeti

section RCLike

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- A differentiable map whose derivative in the direction `v` is `w` at every point satisfies
`f (p + t • v) = f p + t • w`. -/
theorem apply_add_smul_eq_of_fderiv_apply_eq {f : E → F} (hf : Differentiable 𝕜 f) {v : E} {w : F}
    (hd : ∀ q, fderiv 𝕜 f q v = w) (p : E) (t : 𝕜) : f (p + t • v) = f p + t • w := by
  have hl (s : 𝕜) : HasDerivAt (fun s : 𝕜 => f (p + s • v) - s • w) 0 s := by
    have hc : HasDerivAt (fun s : 𝕜 => p + s • v) v s := by
      simpa using ((hasDerivAt_id s).smul_const v).const_add p
    have := ((hf (p + s • v)).hasFDerivAt.comp_hasDerivAt s hc).sub
      ((hasDerivAt_id s).smul_const w)
    simp only [hd, id_eq, one_smul, sub_self] at this
    exact this
  have h := is_const_of_deriv_eq_zero (fun s => (hl s).differentiableAt)
    (fun s => (hl s).deriv) t 0
  simp only [zero_smul, add_zero, sub_zero] at h
  rw [sub_eq_iff_eq_add] at h
  exact h

end RCLike

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

end TauCeti
