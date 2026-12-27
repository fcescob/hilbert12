/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.RingTheory.DedekindDomain.Different.Basic. -/
module

public import Mathlib

public section

open Module

open scoped nonZeroDivisors

namespace FractionalIdeal

variable (R K : Type*) {S L : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
  [Field K] [Algebra R K] [IsFractionRing R K] [Field L] [Algebra K L] [FiniteDimensional K L]
  [Algebra.IsSeparable K L] [CommRing S] [IsDedekindDomain S] [Algebra R L] [Algebra R S]
  [Algebra S L] [IsScalarTower R K L] [IsScalarTower R S L] [IsFractionRing S L]
  [IsIntegralClosure S R L]

section DualEquiv

/-- In a finite separable extension of fraction fields of Dedekind domains, the trace dual
`FractionalIdeal.dual` restricts to an involutive permutation of `(FractionalIdeal S⁰ L)ˣ`. -/
noncomputable def dualEquiv : Equiv.Perm (FractionalIdeal S⁰ L)ˣ where
  toFun I := Units.mk0 (dual R K (I : FractionalIdeal S⁰ L)) (dual_ne_zero R K I.ne_zero)
  invFun I := Units.mk0 (dual R K (I : FractionalIdeal S⁰ L)) (dual_ne_zero R K I.ne_zero)
  left_inv I := Units.ext (dual_dual R K (I : FractionalIdeal S⁰ L))
  right_inv I := Units.ext (dual_dual R K (I : FractionalIdeal S⁰ L))

/-- Coercion of `FractionalIdeal.dualEquiv` to `FractionalIdeal S⁰ L` is `FractionalIdeal.dual`. -/
@[simp]
theorem coe_dualEquiv (I : (FractionalIdeal S⁰ L)ˣ) :
    ((dualEquiv R K I : (FractionalIdeal S⁰ L)ˣ) : FractionalIdeal S⁰ L) =
      dual R K (I : FractionalIdeal S⁰ L) :=
  (rfl)

/-- The trace dual of an invertible fractional ideal `I` is the inverse different `dualEquiv R K 1`
times `I⁻¹`. -/
theorem dualEquiv_eq_mul_inv (I : (FractionalIdeal S⁰ L)ˣ) :
    dualEquiv R K I = dualEquiv R K 1 * I⁻¹ :=
  Units.ext <| by
    rw [Units.val_mul, coe_dualEquiv, coe_dualEquiv, Units.val_one, Units.val_inv_eq_inv_val,
      dual_eq_mul_inv]

end DualEquiv

end FractionalIdeal

end
