/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.MeasureTheory.Integral.Bochner.Affine. -/
module

public import Mathlib
public import TauCeti.LinearAlgebra.Pi
public import TauCeti.MeasureTheory.Integral.Bochner.Periodic
public import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

public section

open MeasureTheory Set

namespace LinearMap

/-- A linear endomorphism of a finite-dimensional real normed space with nonzero determinant is
the underlying linear map of a continuous linear automorphism. -/
private theorem exists_continuousLinearEquiv_of_det_ne_zero {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {L : V →ₗ[ℝ] V} (hdet : LinearMap.det L ≠ 0) :
    ∃ L' : V ≃L[ℝ] V, (L' : V →ₗ[ℝ] V) = L :=
  ⟨(L.equivOfDetNeZero hdet).toContinuousLinearEquiv, by
    rw [LinearEquiv.toLinearEquiv_toContinuousLinearEquiv, LinearEquiv.coe_ofIsUnitDet]⟩

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Change variables under an affine map `T x = p + L x`, for any linear map `L`, with the absolute
determinant as Jacobian: `∫ y in T '' s, f y ∂μ = ∫ x in s, |det L| • f (T x) ∂μ`. This holds for
every integrand and every parameter set, including when the totalized Bochner integrals are zero
because of nonintegrability. For singular `L` both sides are `0`: the image then lies in a proper
affine subspace, which is null. -/
theorem integral_image_affine (L : V →ₗ[ℝ] V) (p : V) (f : V → E) (s : Set V)
    (μ : Measure V) [μ.IsAddHaarMeasure] :
    ∫ y in (fun x ↦ p + L x) '' s, f y ∂μ = ∫ x in s, |LinearMap.det L| • f (p + L x) ∂μ := by
  rcases eq_or_ne (LinearMap.det L) 0 with hdet | hdet
  · have hnull : μ ((fun x ↦ p + L x) '' s) = 0 := by
      rw [← image_image (p + ·) L s, image_add_left, measure_preimage_add,
        Measure.addHaar_image_linearMap, hdet, abs_zero, ENNReal.ofReal_zero, zero_mul]
    simp [setIntegral_measure_zero _ hnull, hdet]
  obtain ⟨L, rfl⟩ := exists_continuousLinearEquiv_of_det_ne_zero hdet
  simp only [LinearEquiv.coe_toLinearMap, ContinuousLinearEquiv.coe_toLinearEquiv]
  let e := L.toHomeomorph.toMeasurableEquiv.trans (MeasurableEquiv.addLeft p)
  have he : ⇑e = (fun x ↦ p + L x) := by
    simp only [e, MeasurableEquiv.coe_trans, MeasurableEquiv.coe_addLeft,
      Homeomorph.toMeasurableEquiv_coe, ContinuousLinearEquiv.coe_toHomeomorph,
      Function.comp_def]
  have hmap : μ.map e = ENNReal.ofReal |(LinearMap.det (L : V →ₗ[ℝ] V))⁻¹| • μ := by
    rw [he]
    exact Measure.map_affine_addHaar_eq_smul μ L p
  have h := setIntegral_map_equiv (μ := μ) e f (e '' s)
  rw [hmap, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _), e.preimage_image, he] at h
  rw [integral_smul, ← h, smul_smul, abs_inv, mul_inv_cancel₀ (abs_ne_zero.mpr hdet), one_smul]

/-- **Affine change of variables on a preimage.** Let `μ` be an additive Haar measure on a
finite-dimensional real normed space with its Borel σ-algebra, and `T x = p + L x` for any linear
map `L`. For any set `s`, the integral of `f ∘ T` over the preimage `T ⁻¹' s` equals the integral
of `f` over `s` divided by `|det L|`:
`∫ x in T ⁻¹' s, f (T x) ∂μ = |det L|⁻¹ • ∫ y in s, f y ∂μ`. Neither measurability nor
integrability is required. For invertible `L` this is `LinearMap.integral_image_affine` for the
parameter set `T ⁻¹' s`, whose image is `s`.
For singular `L` both sides are `0`: the left integrand is invariant under the translations by the
kernel of `L`, and so is its domain, so it is integrable only when it vanishes almost everywhere. -/
theorem integral_preimage_affine (L : V →ₗ[ℝ] V) (p : V) (f : V → E) (s : Set V)
    (μ : Measure V) [μ.IsAddHaarMeasure] :
    ∫ x in (fun x ↦ p + L x) ⁻¹' s, f (p + L x) ∂μ = |LinearMap.det L|⁻¹ • ∫ y in s, f y ∂μ := by
  rcases eq_or_ne (LinearMap.det L) 0 with hdet | hdet
  swap
  · -- `T` is surjective, so `T ⁻¹' s` is a parameter set of `s`.
    obtain ⟨L', hL'⟩ := exists_continuousLinearEquiv_of_det_ne_zero hdet
    have hT : (fun x ↦ p + L x) '' ((fun x ↦ p + L x) ⁻¹' s) = s :=
      image_preimage_eq s fun y ↦ ⟨L'.symm (y - p), by simp [← hL']⟩
    have h := L.integral_image_affine p f ((fun x ↦ p + L x) ⁻¹' s) μ
    rw [hT, integral_smul] at h
    rw [h, smul_smul, inv_mul_cancel₀ (abs_ne_zero.mpr hdet), one_smul]
  -- For singular `L`, the integrand and its domain are invariant under translation by a
  -- nonzero vector `k` of the kernel of `L`.
  rw [hdet, abs_zero, inv_zero, zero_smul]
  obtain ⟨k, hkL, hk⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.bot_lt_ker_of_det_eq_zero hdet).ne'
  have hLk : ∀ x, L (x + k) = L x := fun x ↦ by
    simp [LinearMap.mem_ker.mp hkL]
  have hS : (· + k) ⁻¹' ((fun x ↦ p + L x) ⁻¹' s) = (fun x ↦ p + L x) ⁻¹' s := by
    ext x
    simp only [mem_preimage, hLk]
  have hmp : MeasurePreserving (· + k) (μ.restrict ((fun x ↦ p + L x) ⁻¹' s))
      (μ.restrict ((fun x ↦ p + L x) ⁻¹' s)) := by
    simpa only [hS] using (measurePreserving_add_right μ k).restrict_preimage_emb
      (measurableEmbedding_addRight k) ((fun x ↦ p + L x) ⁻¹' s)
  exact integral_eq_zero_of_ae_add_right_eq hk hmp (ae_of_all _ fun x ↦ by rw [hLk])

/-- **Linear change of variables.** Let `μ` be an additive Haar measure on a finite-dimensional
real normed space with its Borel σ-algebra, and `A` a linear map. The integral of `f ∘ A` equals
the integral of `f` divided by `|det A|`: `∫ x, f (A x) ∂μ = |det A|⁻¹ • ∫ x, f x ∂μ`, where both
sides are `0` when `A` is singular. No integrability or measurability of `f` is needed. This is the
whole-space, translation-free case of `LinearMap.integral_preimage_affine`. -/
theorem _root_.MeasureTheory.Measure.integral_comp_linearMap (μ : Measure V)
    [μ.IsAddHaarMeasure] (f : V → E) (A : V →ₗ[ℝ] V) :
    ∫ x, f (A x) ∂μ = |LinearMap.det A|⁻¹ • ∫ x, f x ∂μ := by
  simpa only [zero_add, preimage_univ, Measure.restrict_univ] using
    A.integral_preimage_affine 0 f univ μ

end LinearMap
