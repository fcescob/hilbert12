/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.Algebra.Module.ZLattice.Covolume. -/
module

public import Mathlib
public import TauCeti.Algebra.Module.ZLattice.BilinFormDual
public import TauCeti.Algebra.Module.ZLattice.Dual

public section

open Asymptotics Filter Metric Module MeasureTheory Submodule

open LinearMap (BilinForm)

namespace TauCeti

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Pulling a full lattice back along a continuous linear automorphism `A` divides its covolume
by `|det A|`, for any Haar measure. Read through images, `covolume (A L) = |det A| * covolume L`.
Mathlib's `ZLattice.covolume_comap` is the measure-preserving case. -/
theorem _root_.ZLattice.covolume_comap_continuousLinearEquiv (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (A : E ≃L[ℝ] E) (μ : Measure E := by volume_tac)
    [μ.IsAddHaarMeasure] :
    ZLattice.covolume (ZLattice.comap ℝ L A.toLinearMap) μ =
      |A.toLinearMap.det|⁻¹ * ZLattice.covolume L μ := by
  let b := Free.chooseBasis ℤ L
  -- The fundamental domain of the pulled-back basis is the image of that of `b` under `A⁻¹`.
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ μ
      (ZLattice.isAddFundamentalDomain b μ),
    ZLattice.covolume_eq_measure_fundamentalDomain _ μ
      (ZLattice.isAddFundamentalDomain (b.ofZLatticeComap ℝ L A.toLinearEquiv) μ),
    Basis.ofZLatticeBasis_comap, ← ZSpan.map_fundamentalDomain, measureReal_def, measureReal_def]
  simp only [ContinuousLinearEquiv.coe_toLinearEquiv, Measure.addHaar_image_continuousLinearEquiv,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
  rw [ContinuousLinearEquiv.toLinearEquiv_symm, LinearEquiv.det_coe_symm, abs_inv]

end NormedSpace

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The fundamental parallelepiped of an orthonormal basis has volume `1`. -/
@[simp]
theorem _root_.OrthonormalBasis.volume_fundamentalDomain {ι : Type*} [Fintype ι]
    (o : OrthonormalBasis ι ℝ E) : volume (ZSpan.fundamentalDomain o.toBasis) = 1 := by
  rw [measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped o.toBasis volume),
    OrthonormalBasis.coe_toBasis, o.volume_parallelepiped]

/-- The fundamental parallelepiped of an orthonormal basis has real volume `1`. -/
@[simp]
theorem _root_.OrthonormalBasis.volume_real_fundamentalDomain {ι : Type*} [Fintype ι]
    (o : OrthonormalBasis ι ℝ E) : volume.real (ZSpan.fundamentalDomain o.toBasis) = 1 := by
  simp [measureReal_def]

/-- The covolume of the dual of a full lattice is the inverse of the covolume of the lattice. -/
@[simp]
theorem _root_.ZLattice.covolume_dual (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    ZLattice.covolume (ZLattice.dual L) = (ZLattice.covolume L)⁻¹ := by
  classical
  -- The covolume of `L^∨ = L^⊥` for the inner product, computed in an orthonormal basis: its
  -- fundamental domain has volume one and the Gram matrix of the inner product in it is `1`.
  let o := stdOrthonormalBasis ℝ E
  have h := BilinForm.covolume_dualSubmodule_mul_covolume (innerₗ E) nondegenerate_inner L volume
    o.toBasis
  rw [o.volume_real_fundamentalDomain, BilinForm.toMatrix_innerₗ_orthonormalBasis, Matrix.det_one,
    abs_one, one_pow, div_one, ← ZLattice.dual_def] at h
  exact eq_inv_of_mul_eq_one_left h

end InnerProductSpace

end TauCeti
