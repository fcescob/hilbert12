/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.Analysis.Distribution.SchwartzSpace.ZLattice. -/
module

public import Mathlib
public import TauCeti.Algebra.Module.ZLattice.Dual
public import TauCeti.Algebra.Module.ZLattice.Summable
public import TauCeti.Analysis.Distribution.SchwartzSpace.Decay

public section

open Complex Filter Module Topology

open scoped Real RealInnerProductSpace SchwartzMap FourierTransform

namespace ZLattice

section Left

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] (L : Submodule ℤ E) [DiscreteTopology L]

/-- The translates `ℓ ↦ f (v + ℓ)` of a Schwartz function are absolutely summable over a discrete
subgroup `L` of a finite-dimensional real normed space. -/
theorem summable_norm_poisson_left (f : 𝓢(E, F)) (v : E) :
    Summable fun ℓ : L ↦ ‖f (v + ℓ)‖ := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r < -finrank ℤ L := ⟨-finrank ℤ L - 1, by linarith⟩
  -- The points `v + ℓ` leave every compact set of `E`, because `L` is closed and discrete.
  have hL : Tendsto ((↑) : L → E) cofinite (cocompact E) :=
    L.toAddSubgroup.tendsto_coe_cofinite_of_isDiscrete (isDiscrete_iff_discreteTopology.mpr ‹_›)
  have ht : Tendsto (fun ℓ : L ↦ v + (ℓ : E)) cofinite (cocompact E) :=
    (Homeomorph.addLeft v).isClosedEmbedding.tendsto_cocompact.comp hL
  refine summable_of_isBigO ((summable_norm_sub_rpow L r hr (-v)).congr fun ℓ ↦ ?_)
    ((f.isBigO_cocompact_rpow r).comp_tendsto ht).norm_left
  simp [add_comm]

/-- The translates `ℓ ↦ f (v + ℓ)` of a Schwartz function with values in a Banach space are
summable over a discrete subgroup `L` of a finite-dimensional real normed space. -/
theorem summable_poisson_left [CompleteSpace F] (f : 𝓢(E, F)) (v : E) :
    Summable fun ℓ : L ↦ f (v + ℓ) :=
  (summable_norm_poisson_left L f v).of_norm

/-- The translates `ℓ ↦ f (x + ℓ)` of a Schwartz function are dominated, uniformly for `x` in a
closed ball, by a single summable family over a discrete subgroup `L`. -/
theorem exists_summable_forall_norm_poisson_left_le (f : 𝓢(E, F)) (R : ℝ) :
    ∃ u : L → ℝ, Summable u ∧
      ∀ ℓ : L, ∀ x ∈ Metric.closedBall (0 : E) R, ‖f (x + ℓ)‖ ≤ u ℓ := by
  set k := finrank ℤ L + 1
  obtain ⟨C, -, hC⟩ := f.exists_norm_le_mul_one_add_norm_pow_inv (E' := E) k
  refine ⟨fun ℓ ↦ C * (1 + R) ^ k * ((1 + ‖(ℓ : E)‖) ^ k)⁻¹,
    (summable_one_add_norm_pow_inv L (r := k) (by omega)).mul_left _, fun ℓ x hx ↦ ?_⟩
  rw [mem_closedBall_zero_iff] at hx
  refine hC (1 + R) (x + ℓ) (ℓ : E) ?_
  -- Peetre's inequality: `1 + ‖ℓ‖ ≤ (1 + R) * (1 + ‖x + ℓ‖)` for `‖x‖ ≤ R`.
  have := norm_sub_le (x + ℓ) x
  rw [add_sub_cancel_left] at this
  nlinarith [norm_nonneg x, norm_nonneg (x + ℓ)]

/-- The periodization `x ↦ ∑' ℓ : L, f (x + ℓ)` of a Schwartz function over a discrete subgroup
`L` is continuous. -/
theorem continuous_tsum_poisson_left [CompleteSpace F] (f : 𝓢(E, F)) :
    Continuous fun x : E ↦ ∑' ℓ : L, f (x + ℓ) := by
  refine continuous_iff_continuousAt.2 fun x₀ ↦ ?_
  obtain ⟨u, hu, hle⟩ := exists_summable_forall_norm_poisson_left_le L f (‖x₀‖ + 1)
  have : ContinuousOn (fun x : E ↦ ∑' ℓ : L, f (x + ℓ)) (Metric.ball x₀ 1) :=
    continuousOn_tsum (fun ℓ ↦ (f.continuous.comp (continuous_add_const _)).continuousOn) hu
      fun ℓ x hx ↦ hle ℓ x <| mem_closedBall_zero_iff.2 <| by
        have := norm_le_norm_add_norm_sub' x x₀
        rw [Metric.mem_ball, dist_eq_norm] at hx
        linarith
  exact this.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))

end Left

end ZLattice
