/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.NumberTheory.NumberField.Discriminant.Basic. -/
module

public import Mathlib

public section

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- The absolute value of the discriminant of a number field is strictly positive. -/
theorem abs_discr_pos (K : Type*) [Field K] [NumberField K] : 0 < |discr K| :=
  abs_pos.mpr (discr_ne_zero K)

end NumberField
