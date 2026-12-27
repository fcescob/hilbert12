/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.NumberTheory.NumberField.CanonicalEmbedding.Basic. -/
module

public import Mathlib

public section

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding

namespace NumberField.mixedEmbedding

open scoped Classical in

/-- The norm `N(x)` of a point of the mixed space is the product of the absolute values of its
real coordinates and of the squared absolute values of its complex coordinates. -/
protected theorem norm_eq_prod_mul_prod {K : Type*} [Field K] [NumberField K]
    (x : mixedSpace K) :
    mixedEmbedding.norm x = (∏ w, ‖x.1 w‖) * ∏ w, ‖x.2 w‖ ^ 2 := by
  rw [mixedEmbedding.norm_apply, prod_eq_prod_mul_prod]
  congr 1
  · exact Finset.prod_congr rfl fun w _ ↦ by
      rw [normAtPlace_apply_of_isReal w.prop, mult_isReal w, pow_one]
  · exact Finset.prod_congr rfl fun w _ ↦ by
      rw [normAtPlace_apply_of_isComplex w.prop, mult_isComplex w]

end NumberField.mixedEmbedding
