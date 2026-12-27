/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.NumberTheory.NumberField.Countable. -/
module

public import Mathlib

public section

namespace NumberField

variable (K : Type*) [Field K] [NumberField K]

/-- The ring of integers of a number field is countable. -/
instance RingOfIntegers.instCountable : Countable (𝓞 K) :=
  Finsupp.Countable.of_moduleFinite (R := ℤ)

end NumberField
