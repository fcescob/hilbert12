/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.Algebra.Module.ZLattice.Summable. -/
module

public import Mathlib
public import TauCeti.Algebra.Module.ZLattice.Basic
public import TauCeti.Analysis.SpecialFunctions.Pow.Summable
public import TauCeti.Topology.DiscreteSubset

public section

open Filter Asymptotics Topology

namespace ZLattice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (L : Submodule ℤ E) [DiscreteTopology L]

/-- On a discrete subgroup `L` of a finite-dimensional real normed space, `(1 + ‖ℓ‖) ^ r` is
summable for every real `r < -rank L`. This shifts the base of Mathlib's
`ZLattice.summable_norm_rpow` by one (`Summable.const_add_rpow`). -/
theorem summable_one_add_norm_rpow (r : ℝ) (hr : r < -Module.finrank ℤ L) :
    Summable fun ℓ : L ↦ (1 + ‖(ℓ : E)‖) ^ r := by
  have h := (summable_norm_rpow L r hr).const_add_rpow
    (hr.le.trans (neg_nonpos.2 (Nat.cast_nonneg _)))
    ((eventually_cofinite_ne 0).mono fun ℓ hℓ ↦ norm_pos_iff.2 hℓ) 1
  simpa only [Submodule.norm_coe] using h

/-- On a discrete subgroup `L` of a finite-dimensional real normed space, `((1 + ‖ℓ‖) ^ r)⁻¹` is
summable as soon as the natural number `r` exceeds the rank of `L`. -/
theorem summable_one_add_norm_pow_inv {r : ℕ} (hr : Module.finrank ℤ L < r) :
    Summable fun ℓ : L ↦ ((1 + ‖(ℓ : E)‖) ^ r)⁻¹ :=
  (summable_one_add_norm_rpow L (-r) (neg_lt_neg (by exact_mod_cast hr))).congr fun ℓ ↦ by
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast]

end ZLattice
