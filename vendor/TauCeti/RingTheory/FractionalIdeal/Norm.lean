/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.RingTheory.FractionalIdeal.Norm. -/
module

public import Mathlib
public import TauCeti.RingTheory.DedekindDomain.Factorization

public section

open IsDedekindDomain

open scoped nonZeroDivisors

namespace FractionalIdeal

section Positivity

variable {R : Type*} [CommRing R] [IsDedekindDomain R] [Module.Free ℤ R] [Module.Finite ℤ R]
  {K : Type*} [CommRing K] [IsDomain K] [Algebra R K] [IsFractionRing R K]

/-- The absolute norm of a fractional ideal is positive if and only if the ideal is nonzero. -/
@[simp]
theorem absNorm_pos_iff {I : FractionalIdeal R⁰ K} : 0 < absNorm I ↔ I ≠ 0 :=
  (absNorm_nonneg I).lt_iff_ne'.trans absNorm_eq_zero_iff.not

/-- The absolute norm of a nonzero fractional ideal is positive. -/
theorem absNorm_pos {I : FractionalIdeal R⁰ K} (hI : I ≠ 0) : 0 < absNorm I :=
  absNorm_pos_iff.mpr hI

end Positivity

end FractionalIdeal

end
