/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.NumberTheory.NumberField.InfinitePlace.Basic. -/
module

public import Mathlib
public import TauCeti.Analysis.SpecialFunctions.Pow.Real

public section

open NumberField NumberField.InfinitePlace

open scoped ComplexOrder

namespace NumberField

variable {K : Type*} [Field K]

section NumberField

variable [NumberField K]

variable (K) in

/-- A number field has at least one infinite place: `0 < r₁ + r₂`. -/
theorem InfinitePlace.nrRealPlaces_add_nrComplexPlaces_pos :
    0 < nrRealPlaces K + nrComplexPlaces K := by
  rw [← card_eq_nrRealPlaces_add_nrComplexPlaces]
  exact Fintype.card_pos

end NumberField

end NumberField
