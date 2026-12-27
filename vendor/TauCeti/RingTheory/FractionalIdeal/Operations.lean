/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.RingTheory.FractionalIdeal.Operations. -/
module

public import Mathlib

public section

open scoped nonZeroDivisors TensorProduct

namespace FractionalIdeal

section Localization

variable {R : Type*} [CommRing R] {S : Submonoid R} {P : Type*} [CommRing P] [Algebra R P]
  [IsLocalization S P]

/-- Scaling the generator of a principal fractional ideal by a unit of the base ring leaves the
ideal unchanged. -/
theorem spanSingleton_smul_eq {r : R} (hr : IsUnit r) (x : P) :
    spanSingleton S (r • x) = spanSingleton S x := by
  rw [← coeToSubmodule_inj, coe_spanSingleton, coe_spanSingleton,
    Submodule.span_singleton_smul_eq hr]

/-- Scaling the generator of a principal fractional ideal by an element of `Rˣ` leaves the ideal
unchanged. -/
@[simp]
theorem spanSingleton_units_smul (u : Rˣ) (x : P) :
    spanSingleton S (u • x) = spanSingleton S x :=
  spanSingleton_smul_eq u.isUnit x

end Localization

/-- The kernel of the principal-ideal map is the image of `Rˣ`: `toPrincipalIdeal R K u` is trivial
exactly when `u` comes from a unit of `R`. This is the left end of the ideal class exact
sequence. -/
lemma toPrincipalIdeal_eq_one_iff {R : Type*} [CommRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] (u : Kˣ) :
    toPrincipalIdeal R K u = 1 ↔ ∃ a : Rˣ, Units.map (algebraMap R K : R →* K) a = u := by
  rw [← Units.val_inj, coe_toPrincipalIdeal, Units.val_one, ← coeToSubmodule_inj,
    coe_spanSingleton, coe_one, Submodule.span_singleton_eq_one_iff]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, Units.ext ha.symm⟩, fun ⟨a, ha⟩ ↦ ⟨a, by rw [← ha]; rfl⟩⟩

end FractionalIdeal
