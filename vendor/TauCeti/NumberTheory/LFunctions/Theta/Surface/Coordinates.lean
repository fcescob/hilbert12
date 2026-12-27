/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.NumberTheory.LFunctions.Theta.Surface.Coordinates. -/
module

public import Mathlib
public import TauCeti.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.NumberTheory.LFunctions.Theta.UnitFundamentalDomain

public section

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding

open scoped Topology

namespace TauCeti.LFunctions

variable {K : Type*} [Field K] [NumberField K]

/-- Scale an archimedean parameter by `t^(1/[K : ℚ])`. On the norm-one surface its
norm is `t`, so this is the radial coordinate measured by the field norm. -/
noncomputable def surfaceScale (x : realSpace K) (t : ℝ) : realSpace K :=
  fun w ↦ x w * t ^ (1 / (Module.finrank ℚ K : ℝ))

@[simp]
theorem surfaceScale_apply (x : realSpace K) (t : ℝ) (w : InfinitePlace K) :
    surfaceScale x t w = x w * t ^ (1 / (Module.finrank ℚ K : ℝ)) := (rfl)

@[simp]
theorem surfaceScale_one (x : realSpace K) : surfaceScale x 1 = x := by
  ext w
  simp

/-- Successive radial scalings multiply their norm coordinates, the first being nonnegative. -/
theorem surfaceScale_surfaceScale (x : realSpace K) {s : ℝ} (hs : 0 ≤ s) (t : ℝ) :
    surfaceScale (surfaceScale x s) t = surfaceScale x (s * t) := by
  ext w
  simp [surfaceScale_apply, Real.mul_rpow_of_nonneg_left hs, mul_assoc]

theorem surfaceScale_pos {x : realSpace K} (hx : ∀ w, 0 < x w) {t : ℝ} (ht : 0 < t)
    (w : InfinitePlace K) : 0 < surfaceScale x t w :=
  mul_pos (hx w) (Real.rpow_pos_of_pos ht _)

/-- Radial scaling multiplies the archimedean norm by exactly `t`. -/
theorem archNorm_surfaceScale (x : realSpace K) {t : ℝ} (ht : 0 ≤ t) :
    archNorm (surfaceScale x t) = archNorm x * t := by
  classical
  have hn : (Module.finrank ℚ K : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt (Module.finrank_pos (R := ℚ) (M := K)))
  simp only [archNorm_apply, surfaceScale_apply, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, sum_mult_eq]
  rw [← Real.rpow_natCast, ← Real.rpow_mul ht, one_div_mul_cancel hn, Real.rpow_one]

/-- Remove the norm coordinate of a parameter. For positive `y`, this is
`y / archNorm(y)^(1/[K : ℚ])` and belongs to the norm-one hypersurface. -/
noncomputable def surfacePart (y : realSpace K) : realSpace K :=
  surfaceScale y (archNorm y)⁻¹

theorem surfacePart_def (y : realSpace K) :
    surfacePart y = surfaceScale y (archNorm y)⁻¹ := (rfl)

@[simp]
theorem surfacePart_apply (y : realSpace K) (hy : 0 ≤ archNorm y) (w : InfinitePlace K) :
    surfacePart y w = y w / (archNorm y) ^ (1 / (Module.finrank ℚ K : ℝ)) := by
  simp [surfacePart_def, Real.inv_rpow hy, div_eq_mul_inv]

/-- The normalized parameter is positive and has norm one. -/
theorem surfacePart_mem_normOneSurface {y : realSpace K} (hy : ∀ w, 0 < y w) :
    surfacePart y ∈ normOneSurface K := by
  have hN := archNorm_pos hy
  apply mem_normOneSurface.mpr
  exact ⟨surfaceScale_pos hy (inv_pos.mpr hN), by
    rw [surfacePart_def, archNorm_surfaceScale _ (inv_nonneg.mpr hN.le), mul_inv_cancel₀ hN.ne']⟩

/-- Recover a positive parameter from its surface part and its norm. -/
@[simp]
theorem surfaceScale_surfacePart {y : realSpace K} (hy : ∀ w, 0 < y w) :
    surfaceScale (surfacePart y) (archNorm y) = y := by
  have hN := archNorm_pos hy
  rw [surfacePart_def, surfaceScale_surfaceScale _ (inv_nonneg.mpr hN.le),
    inv_mul_cancel₀ hN.ne', surfaceScale_one]

/-- A positive radial scaling does not change the surface coordinate. -/
@[simp]
theorem surfacePart_surfaceScale {x : realSpace K} (hx : x ∈ normOneSurface K)
    {t : ℝ} (ht : 0 < t) : surfacePart (surfaceScale x t) = x := by
  rw [surfacePart_def, archNorm_surfaceScale _ ht.le, (mem_normOneSurface.mp hx).2, one_mul,
    surfaceScale_surfaceScale _ ht.le, mul_inv_cancel₀ ht.ne',
    surfaceScale_one]

/-- The norm of a scaled surface point is its radial coordinate. -/
@[simp]
theorem archNorm_surfaceScale_of_mem_normOneSurface {x : realSpace K}
    (hx : x ∈ normOneSurface K) {t : ℝ} (ht : 0 ≤ t) :
    archNorm (surfaceScale x t) = t := by
  simp [archNorm_surfaceScale x ht, (mem_normOneSurface.mp hx).2]

/-- Joint continuity of radial scaling on all real radial coordinates. -/
theorem continuous_surfaceScale :
    Continuous (fun p : realSpace K × ℝ ↦ surfaceScale p.1 p.2) := by
  exact continuous_pi fun w ↦ ((continuous_apply w).comp continuous_fst).mul
    (continuous_snd.rpow_const fun _ ↦ Or.inr (by positivity))

/-- Normalization is measurable on all of `realSpace K`, including where the norm vanishes. -/
theorem measurable_surfacePart : Measurable (surfacePart : realSpace K → realSpace K) :=
  Measurable.of_eval fun w ↦ (measurable_pi_apply w).mul
    ((continuous_archNorm.measurable.inv).pow_const _)

/-- Scaling a parameter by `c > 0` does not change its surface part. -/
theorem surfacePart_smul {c : ℝ} (hc : 0 < c) (y : realSpace K) :
    surfacePart (c • y) = surfacePart y := by
  have hcn : 0 < c ^ Module.finrank ℚ K := pow_pos hc _
  have hsmul : c • y = surfaceScale y (c ^ Module.finrank ℚ K) := by
    ext w
    rw [surfaceScale_apply, one_div, Real.pow_rpow_inv_natCast hc.le Module.finrank_pos.ne',
      Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [surfacePart_def, surfacePart_def, hsmul, surfaceScale_surfaceScale _ hcn.le,
    archNorm_surfaceScale _ hcn.le, mul_inv, mul_comm (archNorm y)⁻¹,
    ← mul_assoc, mul_inv_cancel₀ hcn.ne', one_mul]

/-- Unit scaling acts only on the surface coordinate, not on the radial coordinate. -/
@[simp]
theorem surfaceScale_unitScale (u : (𝓞 K)ˣ) (x : realSpace K) (t : ℝ) :
    surfaceScale (unitScale u x) t = unitScale u (surfaceScale x t) := by
  ext w
  simp [mul_assoc]

@[simp]
theorem surfacePart_unitScale (u : (𝓞 K)ˣ) (y : realSpace K) :
    surfacePart (unitScale u y) = unitScale u (surfacePart y) := by
  simp [surfacePart_def]

/-- Inverting a parameter of nonnegative norm inverts its surface coordinate. -/
theorem surfacePart_inv {y : realSpace K} (hy : 0 ≤ archNorm y) :
    surfacePart y⁻¹ = (surfacePart y)⁻¹ := by
  ext w
  simp only [surfacePart_def, surfaceScale_apply, Pi.inv_apply, archNorm_inv, inv_inv,
    mul_inv, Real.inv_rpow hy]

/-- Inverting a radially scaled parameter inverts both coordinates. -/
theorem surfaceScale_inv (x : realSpace K) {t : ℝ} (ht : 0 ≤ t) :
    (surfaceScale x t)⁻¹ = surfaceScale x⁻¹ t⁻¹ := by
  ext w
  simp [Real.inv_rpow ht, mul_comm]

/-- Multiplication by a norm-one parameter translates only the surface coordinate. -/
theorem surfacePart_mul {c : realSpace K} (hc : archNorm c = 1) (y : realSpace K) :
    surfacePart (c * y) = c * surfacePart y := by
  ext w
  simp [surfacePart_def, map_mul, hc, mul_assoc]

end TauCeti.LFunctions
