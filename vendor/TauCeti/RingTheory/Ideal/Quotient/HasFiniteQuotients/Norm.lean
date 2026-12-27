/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.RingTheory.Ideal.Quotient.HasFiniteQuotients.Norm. -/
module

public import Mathlib

public section

namespace TauCeti

open scoped nonZeroDivisors

/-- The absolute norm on nonzero ideals of an infinite Dedekind domain with finite quotients is Northcott.
For nonzero ideals it equals quotient cardinality, whose sublevel sets are finite by
`Ring.HasFiniteQuotients.finite_cardQuot_le`. -/
instance instNorthcottAbsNormNonZeroDivisors {R : Type*} [CommRing R] [IsDedekindDomain R]
    [Infinite R] [Ring.HasFiniteQuotients R] :
    Northcott (fun I : (Ideal R)⁰ ↦ Ideal.absNorm (I : Ideal R)) := by
  constructor
  intro B
  exact (Ring.HasFiniteQuotients.finite_absNorm_le (S := R) B).preimage
    Subtype.val_injective.injOn

end TauCeti
