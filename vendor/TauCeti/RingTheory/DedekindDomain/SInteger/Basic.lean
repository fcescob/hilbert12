/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.RingTheory.DedekindDomain.SInteger.Basic. -/
module

public import Mathlib
public import TauCeti.RingTheory.DedekindDomain.Ideal.Basic
public import TauCeti.RingTheory.Localization.DenIdeal

public section

open IsDedekindDomain FractionalIdeal

open scoped nonZeroDivisors

namespace IsDedekindDomain

variable {R : Type*} [CommRing R] [IsDedekindDomain R] (K : Type*) [Field K] [Algebra R K]
  [IsFractionRing R K] (S : Set (HeightOneSpectrum R))

/-- The denominator ideal of an element that is integral at a prime `w` — that is,
`w.valuation K x ≤ 1`, the only hypothesis taken — is not contained in `w.asIdeal`: integrality
at `w` produces a denominator away from `w`. -/
lemma denIdeal_not_le {x : K} {w : HeightOneSpectrum R} (hx : w.valuation K x ≤ 1) :
    ¬ Algebra.denIdeal K x ≤ w.asIdeal := by
  obtain ⟨n, d, hnd⟩ := HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer w x hx
  refine fun hle ↦ d.property (hle ?_)
  rw [Algebra.mem_denIdeal_iff]
  exact ⟨n, by rw [mul_comm]; exact hnd⟩

end IsDedekindDomain

end
