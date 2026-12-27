/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex, Bastiaan J Braams
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.Analysis.MellinTransform.Basic. -/
module

public import Mathlib
public import TauCeti.Analysis.SpecialFunctions.Pow.Complex

public section

open Set MeasureTheory Complex ComplexConjugate

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Functions that agree almost everywhere on `(0, ∞)` have the same Mellin transform,
with the same convergence. -/
theorem hasMellin_congr_ae {f g : ℝ → E} (h : f =ᵐ[volume.restrict (Ioi 0)] g) {s : ℂ} {m : E} :
    HasMellin f s m ↔ HasMellin g s m := by
  have h' := h.mono fun t ht ↦ congrArg (fun z : E ↦ (t : ℂ) ^ (s - 1) • z) ht
  simp only [HasMellin, MellinConvergent, IntegrableOn, mellin,
    integrable_congr h', integral_congr_ae h']

/-- Functions that agree on `(0, ∞)` have the same Mellin transform, with the same convergence. -/
theorem hasMellin_congr {f g : ℝ → E} (h : EqOn f g (Ioi 0)) {s : ℂ} {m : E} :
    HasMellin f s m ↔ HasMellin g s m :=
  hasMellin_congr_ae (h.eventuallyEq_of_mem (ae_restrict_mem measurableSet_Ioi))

/-- For a measurable `s ⊆ (0, ∞)`, the Mellin transform of `s.indicator f` converges exactly when
the Mellin integrand of `f` is integrable on `s`. -/
theorem mellinConvergent_indicator_iff_of_subset_Ioi {f : ℝ → E} {s : Set ℝ}
    (hs : MeasurableSet s) (hs0 : s ⊆ Ioi 0) {z : ℂ} :
    MellinConvergent (s.indicator f) z ↔ IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (z - 1) • f t) s := by
  simp_rw [MellinConvergent, ← indicator_smul, integrableOn_indicator_iff hs,
    inter_eq_left.mpr hs0]

/-- For a measurable `s ⊆ (0, ∞)`, the Mellin transform of `s.indicator f` is the Mellin integral
of `f` over `s`. -/
theorem mellin_indicator_of_subset_Ioi (f : ℝ → E) {s : Set ℝ} (hs : MeasurableSet s)
    (hs0 : s ⊆ Ioi 0) (z : ℂ) :
    mellin (s.indicator f) z = ∫ t : ℝ in s, (t : ℂ) ^ (z - 1) • f t := by
  simp_rw [mellin, ← indicator_smul, setIntegral_indicator hs, inter_eq_right.mpr hs0]

/-- For `0 ≤ a`, the Mellin transform of `(Ioi a).indicator f` converges at `s` exactly when the
upper Mellin integrand `u ^ (s - 1) • f u` is integrable on `Ioi a`. -/
theorem mellinConvergent_indicator_Ioi_iff {f : ℝ → E} {a : ℝ} (ha : 0 ≤ a) {s : ℂ} :
    MellinConvergent ((Ioi a).indicator f) s ↔
      IntegrableOn (fun u : ℝ ↦ (u : ℂ) ^ (s - 1) • f u) (Ioi a) :=
  mellinConvergent_indicator_iff_of_subset_Ioi measurableSet_Ioi (Ioi_subset_Ioi ha)

/-- For `0 ≤ a`, the Mellin transform of `(Ioi a).indicator f` is the upper Mellin integral of
`f` over `Ioi a`. -/
theorem mellin_indicator_Ioi (f : ℝ → E) {a : ℝ} (ha : 0 ≤ a) (s : ℂ) :
    mellin ((Ioi a).indicator f) s = ∫ (u : ℝ) in Ioi a, (u : ℂ) ^ (s - 1) • f u :=
  mellin_indicator_of_subset_Ioi f measurableSet_Ioi (Ioi_subset_Ioi ha) s

/-- The Mellin transform of an upper closed-ray indicator equals the upper Mellin integral.
The boundary point has measure zero; the cutoff may be zero. -/
theorem mellin_indicator_Ici (f : ℝ → E) {a : ℝ} (ha : 0 ≤ a) (s : ℂ) :
    mellin ((Ici a).indicator f) s = ∫ (u : ℝ) in Ioi a, (u : ℂ) ^ (s - 1) • f u := by
  rw [← mellin_indicator_Ioi f ha s]
  simp only [mellin]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (indicator_ae_eq_of_ae_eq_set (f := f)
    (Ioi_ae_eq_Ici (a := a)))] with t ht
  rw [ht]

/-- The Mellin integral of `t ↦ f t⁻¹` converges absolutely at `s` exactly when that of `f`
converges absolutely at `-s`; this is the convergence companion of `mellin_comp_inv`. -/
theorem mellinConvergent_comp_inv_iff (f : ℝ → E) (s : ℂ) :
    MellinConvergent (fun t ↦ f t⁻¹) s ↔ MellinConvergent f (-s) := by
  have hs : s / ((-1 : ℝ) : ℂ) = -s := by push_cast; ring
  simpa only [Real.rpow_neg_one, hs] using
    MellinConvergent.comp_rpow (f := f) (s := s) (a := -1) (by norm_num)

end TauCeti
