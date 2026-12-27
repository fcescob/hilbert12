/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.NumberTheory.LFunctions.Theta.UnitCone. -/
module

public import Mathlib
public import TauCeti.NumberTheory.LFunctions.Theta.GammaIntegral
public import TauCeti.NumberTheory.LFunctions.Theta.Mellin.Kernel
public import TauCeti.NumberTheory.LFunctions.Theta.Surface.Cone

public section

noncomputable section

open Complex MeasureTheory Set NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
  NumberField.Units

open scoped ENNReal

namespace TauCeti.LFunctions

variable {K : Type*} [Field K] [NumberField K]

/-- If `f` is `archHaar`-integrable, the integrals of `y ↦ ‖f (unitScale u y)‖` over `unitCone D`
(equivalently, the integrals of `‖f‖` over the unit translates of `unitCone D`) are summable over
`(𝓞 K)ˣ`. -/
theorem summable_setIntegral_norm_unitCone {E : Type*} [NormedAddCommGroup E]
    {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D) {f : realSpace K → E}
    (hf : Integrable f (archHaar K)) :
    Summable fun u : (𝓞 K)ˣ ↦ ∫ y in unitCone D, ‖f (unitScale u y)‖ ∂archHaar K :=
  (hD.hasSum_integral_unitCone_unitScale hf.norm).summable

/-- **Unit-orbit unfolding of `archHaar` (`tsum` form).** -/
theorem torsionOrder_smul_integral_archHaar_eq_tsum_unitCone {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D)
    {f : realSpace K → E} (hf : Integrable f (archHaar K)) :
    Units.torsionOrder K • ∫ y, f y ∂archHaar K =
      ∑' u : (𝓞 K)ˣ, ∫ y in unitCone D, f (unitScale u y) ∂archHaar K :=
  (hD.hasSum_integral_unitCone_unitScale hf).tsum_eq.symm

open scoped Classical in

/-- **The radial Mellin substitution in Hecke's integral.** For a measurable bounded set `D`, if
the norm-weighted theta integrand `y ↦ (archNorm y : ℂ) ^ (s / 2) * (latticeTheta L y - 1)` is
absolutely integrable over `unitCone D`, then the Mellin transform at `s / 2` of `mellinKernel D L`
minus its constant term `(2^r₂ / w) * (surfaceHaar K).real (Subtype.val ⁻¹' D)` is
`(2^r₂ / w) (V_L²)^(s/2)` times that cone integral. The power of the covolume comes from the
substitution `u = V_L² t`, not from a Jacobian factor in `dt / t`. -/
theorem hasMellin_mellinKernel_sub {D : Set (realSpace K)} (hDm : MeasurableSet D)
    (hD : Bornology.IsBounded D) (L : Submodule ℤ (mixedSpace K)) [DiscreteTopology L]
    [IsZLattice ℝ L] (s : ℂ)
    (h : IntegrableOn (fun y ↦ (archNorm y : ℂ) ^ (s / 2) * (latticeTheta L y - 1))
      (unitCone D) (archHaar K)) :
    HasMellin (fun u ↦ mellinKernel D L u -
        (2 : ℂ) ^ nrComplexPlaces K / (Units.torsionOrder K : ℂ) *
          (surfaceHaar K).real (Subtype.val ⁻¹' D)) (s / 2)
      ((2 : ℂ) ^ nrComplexPlaces K / (Units.torsionOrder K : ℂ) *
        (ZLattice.covolume L ^ 2 : ℂ) ^ (s / 2) *
          ∫ y in unitCone D, (archNorm y : ℂ) ^ (s / 2) * (latticeTheta L y - 1)
            ∂archHaar K) := by
  let F : ℝ → ℂ := fun t ↦ ∫ x in Subtype.val ⁻¹' D,
    (latticeTheta L (surfaceScale (x : realSpace K) t) - 1) ∂surfaceHaar K
  let c : ℂ := (2 : ℂ) ^ nrComplexPlaces K / (Units.torsionOrder K : ℂ)
  have hV : 0 < ZLattice.covolume L := ZLattice.covolume_pos L
  have hF : HasMellin F (s / 2)
      (∫ y in unitCone D, (archNorm y : ℂ) ^ (s / 2) * (latticeTheta L y - 1) ∂archHaar K) :=
    hasMellin_integral_surfaceScale hDm (s / 2) h
  have havg (u : ℝ) (hu : 0 < u) : c • F (u / ZLattice.covolume L ^ 2) =
      mellinKernel D L u - c * (surfaceHaar K).real (Subtype.val ⁻¹' D) := by
    rw [mellinKernel_sub_eq_integral_sub_one hDm hD L hu]
    simp only [F, c, smul_eq_mul]
  simpa only [c, smul_eq_mul, Complex.ofReal_pow] using
    (hasMellin_congr havg).mp (hF.const_smul_comp_div c (sq_pos_of_pos hV))

variable {D : Set (realSpace K)} {s : ℂ}

end TauCeti.LFunctions
