/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.NumberTheory.ArithmeticDirichletSeries.Basic. -/
module

public import Mathlib
public import TauCeti.RingTheory.DedekindDomain.Ideal.Basic

public section

namespace TauCeti

open NumberField nonZeroDivisors

variable (K : Type*) [Field K]

/-- An **ideal arithmetic function** over a field `K`: a complex-valued function on the nonzero
ideals of `𝓞 K`.

The domain is `(Ideal (𝓞 K))⁰`, Mathlib's non-zero-divisor submonoid. Since the ring of integers is
a domain, its elements are exactly the ideals different from `⊥`. For number fields, keeping `⊥`
out of the carrier ensures that later divisor sums use only the nonzero-ideal factorization
theory. -/
abbrev IdealArithmeticFunction := (Ideal (𝓞 K))⁰ → ℂ

namespace IdealArithmeticFunction

variable {K}

/-- An ideal arithmetic function is multiplicative when it takes the unit ideal to `1` and
respects products of relatively prime nonzero ideals. This is weaker than the complete
multiplicativity carried by `MultiplicativeIdealWeight`. -/
structure IsMultiplicative (f : IdealArithmeticFunction K) : Prop where
  /-- A multiplicative ideal arithmetic function takes the unit ideal to `1`. -/
  map_one : f 1 = 1
  /-- A multiplicative ideal arithmetic function respects products of relatively prime ideals. -/
  map_mul_of_isRelPrime {I J : (Ideal (𝓞 K))⁰}
    (hIJ : IsRelPrime (I : Ideal (𝓞 K)) (J : Ideal (𝓞 K))) : f (I * J) = f I * f J

/-- Restrict a function on all integral ideals to the nonzero ideals. -/
def restrict (g : Ideal (𝓞 K) → ℂ) : IdealArithmeticFunction K := fun I => g I

@[simp]
theorem restrict_apply (g : Ideal (𝓞 K) → ℂ) (I : (Ideal (𝓞 K))⁰) : restrict g I = g I := by
  simp [restrict]

end IdealArithmeticFunction

end TauCeti
