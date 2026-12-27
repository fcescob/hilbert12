/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.RingTheory.Ideal.Norm.AbsNorm. -/
module

public import Mathlib
public import TauCeti.LinearAlgebra.Pi

public section

namespace Ideal

variable (R : Type*) [CommRing R] [IsDedekindDomain R] [Infinite R] [Ring.HasFiniteQuotients R]

open scoped nonZeroDivisors

/-- The fibre of nonzero ideals of absolute norm `i` is finite. -/
theorem finite_absNormFiber (i : ℕ) : {J : (Ideal R)⁰ | absNorm (J : Ideal R) = i}.Finite :=
  ((Ring.HasFiniteQuotients.finite_absNorm_le (S := R) i).preimage
    Subtype.val_injective.injOn).subset fun _ h ↦ le_of_eq h

/-- The finite set of nonzero ideals of absolute norm `i` in an infinite Dedekind domain with finite
quotients. -/
noncomputable def absNormFiber (i : ℕ) : Finset (Ideal R)⁰ :=
  (finite_absNormFiber R i).toFinset

variable {R} in

/-- A nonzero ideal belongs to the fibre at `i` exactly when its absolute norm is `i`. -/
@[simp]
theorem mem_absNormFiber {i : ℕ} {J : (Ideal R)⁰} :
    J ∈ absNormFiber R i ↔ absNorm (J : Ideal R) = i := by
  simp [absNormFiber]

/-- The absolute-norm fibre, viewed as a set, is the preimage of `{i}` under the absolute norm. -/
theorem coe_absNormFiber (i : ℕ) :
    (absNormFiber R i : Set (Ideal R)⁰) = (fun J : (Ideal R)⁰ ↦ absNorm (J : Ideal R)) ⁻¹' {i} := by
  ext J
  simp

/-- No nonzero ideal has absolute norm zero. -/
@[simp]
theorem absNormFiber_zero : absNormFiber R 0 = ∅ := by
  ext J
  simp only [mem_absNormFiber, Finset.notMem_empty, iff_false, absNorm_apply]
  exact (Ring.HasFiniteQuotients.cardQuot_pos (J : Ideal R)
    (mem_nonZeroDivisors_iff_ne_zero.mp J.property)).ne'

/-- The unit ideal is the unique nonzero ideal of absolute norm one. -/
@[simp]
theorem absNormFiber_one : absNormFiber R 1 = {1} := by
  ext J
  simp [absNorm_eq_one_iff, Subtype.ext_iff]

end Ideal
