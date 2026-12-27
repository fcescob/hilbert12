/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.MeasureTheory.Function.LocallyIntegrable. -/
module

public import Mathlib

public section

open MeasureTheory Set TopologicalSpace

namespace MeasureTheory

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace F] [ESeminormedAddMonoid F]
  {μ : Measure E} [μ.IsAddHaarMeasure] {Ω V : Set E} {u : E → F} {R : ℝ}

/-- Local integrability for an additive Haar measure is preserved by a linear change of variables
whose image stays in the original domain. -/
theorem LocallyIntegrableOn.comp_continuousLinearEquiv_of_mapsTo
    (hu : LocallyIntegrableOn u Ω μ) (e : E ≃L[ℝ] E) (hVΩ : MapsTo e V Ω) :
    LocallyIntegrableOn (fun x => u (e x)) V μ := by
  intro x hx
  obtain ⟨s, hs, hus⟩ := hu (e x) (hVΩ hx)
  refine ⟨e ⁻¹' s, e.continuous.continuousWithinAt.tendsto_nhdsWithin hVΩ hs, ?_⟩
  have he : μ.map e = ENNReal.ofReal |(LinearMap.det (e : E →ₗ[ℝ] E))⁻¹| • μ :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar μ (LinearEquiv.isUnit_det' _).ne_zero
  have hmap : IntegrableOn u s (μ.map e) := by
    rw [he, IntegrableOn, Measure.restrict_smul]
    exact hus.integrable.smul_measure ENNReal.ofReal_ne_top
  exact e.toHomeomorph.measurableEmbedding.integrableOn_map_iff.1 hmap

/-- Local integrability for an additive Haar measure is preserved by a nonzero dilation whose
image stays in the original domain. -/
theorem LocallyIntegrableOn.comp_smul_of_mapsTo (hu : LocallyIntegrableOn u Ω μ) (hR : R ≠ 0)
    (hVΩ : MapsTo (R • ·) V Ω) :
    LocallyIntegrableOn (fun x => u (R • x)) V μ :=
  hu.comp_continuousLinearEquiv_of_mapsTo
    (LinearEquiv.smulOfNeZero ℝ E R hR).toContinuousLinearEquiv hVΩ

end MeasureTheory

namespace MeasureTheory.LocallyIntegrableOn

section OrderIntervals

variable {X ε : Type*} [MeasurableSpace X] [TopologicalSpace X] [Preorder X] [CompactIccSpace X]
  [TopologicalSpace ε] [ContinuousENorm ε] [PseudoMetrizableSpace ε] {μ : Measure X} {f : X → ε}
  {a : X}

/-- A function locally integrable on `[a, ∞)` is integrable on every interval `[a, b]`. -/
theorem integrableOn_Icc_of_Ici (hf : LocallyIntegrableOn f (Ici a) μ) (b : X) :
    IntegrableOn f (Icc a b) μ :=
  hf.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc

/-- A function locally integrable on `[a, ∞)` is integrable on every interval `(a, b]`. -/
theorem integrableOn_Ioc_of_Ici (hf : LocallyIntegrableOn f (Ici a) μ) (b : X) :
    IntegrableOn f (Ioc a b) μ :=
  (hf.integrableOn_Icc_of_Ici b).mono_set Ioc_subset_Icc_self

end OrderIntervals

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] {μ : Measure X}

section RelativeExtension

variable [OpensMeasurableSpace X] [LocallyCompactSpace X] [T2Space X]
  {F : Type*} [TopologicalSpace F] [ESeminormedAddMonoid F] [PseudoMetrizableSpace F]
  {f : X → F} {s t K : Set X}

/-- Extension by zero preserves local integrability on `t` when the function vanishes off a
closed set `K` and `t ∩ K` lies in its original domain `s`, which is null-measurable. The support
may meet the boundary of `t`; it need not be compact. -/
theorem indicator_of_isClosed (hf : LocallyIntegrableOn f s μ) (hs : NullMeasurableSet s μ)
    (ht : IsLocallyClosed t) (hK : IsClosed K) (hKs : t ∩ K ⊆ s)
    (hzero : ∀ᵐ x ∂μ.restrict s, x ∉ K → f x = 0) :
    LocallyIntegrableOn (s.indicator f) t μ := by
  apply (locallyIntegrableOn_iff ht).2
  intro C hCt hC
  have hCK : C ∩ K ⊆ s := fun x hx => hKs ⟨hCt hx.1, hx.2⟩
  have hi := (hf.integrableOn_compact_subset hCK (hC.inter_right hK)).integrable_indicator
    (hC.isClosed.measurableSet.inter hK.measurableSet)
  refine (hi.mono_measure Measure.restrict_le_self).congr ?_
  filter_upwards [ae_restrict_mem hC.isClosed.measurableSet,
    ((ae_restrict_iff'₀ hs).1 hzero).filter_mono
      (ae_mono Measure.restrict_le_self)] with x hxC hx
  by_cases hxK : x ∈ K
  · simp [hxC, hxK, hCK ⟨hxC, hxK⟩]
  · by_cases hxs : x ∈ s
    · simp [hxC, hxK, hxs, hx hxs hxK]
    · simp [hxC, hxK, hxs]

end RelativeExtension

end MeasureTheory.LocallyIntegrableOn
