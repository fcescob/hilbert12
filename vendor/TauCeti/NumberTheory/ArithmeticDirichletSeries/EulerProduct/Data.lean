/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Data. -/
module

public import Mathlib
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Basic
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Weight

public section

namespace TauCeti

open scoped nonZeroDivisors NumberField

open IsDedekindDomain (HeightOneSpectrum)

/-- The algebraic coefficient data of an ideal Euler product. The local prime-power series is
canonically derived from `toIdealArithmeticFunction`. -/
structure EulerProductData (K : Type*) [Field K] [NumberField K] where
  /-- The coefficients indexed by nonzero integral ideals. -/
  toIdealArithmeticFunction : IdealArithmeticFunction K
  /-- Coprime multiplicativity, the exact algebraic hypothesis used by an Euler product. -/
  isMultiplicative : toIdealArithmeticFunction.IsMultiplicative

namespace EulerProductData

variable {K : Type*} [Field K] [NumberField K]

instance : CoeFun (EulerProductData K) fun _ ↦ ((Ideal (𝓞 K))⁰) → ℂ where
  coe D := D.toIdealArithmeticFunction

@[ext]
theorem ext {D E : EulerProductData K} (h : ∀ I, D I = E I) : D = E := by
  cases D with
  | mk D _ =>
    cases E with
    | mk E _ =>
      congr
      funext I
      exact h I

/-- Euler-product data take the unit ideal to one. -/
@[simp]
theorem apply_one (D : EulerProductData K) : D 1 = 1 :=
  D.isMultiplicative.map_one

/-- The canonical local arithmetic factor of bundled Euler-product data at a height-one prime. -/
noncomputable def localArithmeticFactor (D : EulerProductData K)
    (P : HeightOneSpectrum (𝓞 K)) : ArithmeticFunction ℂ :=
  D.toIdealArithmeticFunction.localArithmeticFactor P

/-- The bundled local arithmetic factor is the canonical factor of its coefficient function. -/
theorem localArithmeticFactor_eq (D : EulerProductData K)
    (P : HeightOneSpectrum (𝓞 K)) :
    D.localArithmeticFactor P = D.toIdealArithmeticFunction.localArithmeticFactor P :=
  (rfl)

/-- At a power of `N(P)`, the bundled local arithmetic factor is the corresponding prime-power
coefficient. -/
@[simp]
theorem localArithmeticFactor_apply_pow (D : EulerProductData K)
    (P : HeightOneSpectrum (𝓞 K)) (n : ℕ) :
    D.localArithmeticFactor P (Ideal.absNorm P.asIdeal ^ n) =
      D (P.primeIdealPow n) :=
  IdealArithmeticFunction.localArithmeticFactor_apply_pow D.toIdealArithmeticFunction P n

/-- Away from the powers of `N(P)`, the bundled local arithmetic factor vanishes. Together with
`localArithmeticFactor_apply_pow` this determines it at every natural number. -/
@[simp]
theorem localArithmeticFactor_apply_eq_zero_of_not_exists_pow_eq (D : EulerProductData K)
    (P : HeightOneSpectrum (𝓞 K)) {m : ℕ}
    (hm : ¬ ∃ n : ℕ, Ideal.absNorm P.asIdeal ^ n = m) :
    D.localArithmeticFactor P m = 0 :=
  IdealArithmeticFunction.localArithmeticFactor_apply_eq_zero_of_not_exists_pow_eq
    D.toIdealArithmeticFunction P hm

/-- A completely multiplicative ideal weight supplies Euler-product data. -/
noncomputable def ofMultiplicativeIdealWeight (χ : MultiplicativeIdealWeight K) :
    EulerProductData K where
  toIdealArithmeticFunction := χ.toIdealArithmeticFunction
  isMultiplicative := χ.isMultiplicative_toIdealArithmeticFunction

/-- The coefficient function underlying the Euler-product data of a multiplicative ideal weight. -/
@[simp]
theorem toIdealArithmeticFunction_ofMultiplicativeIdealWeight (χ : MultiplicativeIdealWeight K) :
    (ofMultiplicativeIdealWeight χ).toIdealArithmeticFunction = χ.toIdealArithmeticFunction := by
  funext I
  rfl

@[simp]
theorem ofMultiplicativeIdealWeight_apply (χ : MultiplicativeIdealWeight K)
    (I : (Ideal (𝓞 K))⁰) : ofMultiplicativeIdealWeight χ I = χ I := by
  exact MultiplicativeIdealWeight.toIdealArithmeticFunction_apply χ I

/-- Restrict Euler-product data away from a set of height-one primes, leaving its
coefficients unchanged on ideals prime to that set and setting the others to zero. -/
noncomputable def restrictAway (D : EulerProductData K)
    (S : Set (HeightOneSpectrum (𝓞 K))) : EulerProductData K where
  toIdealArithmeticFunction :=
    IdealArithmeticFunction.supportedPart D.toIdealArithmeticFunction Sᶜ
  isMultiplicative := D.isMultiplicative.supportedPart Sᶜ

open scoped Classical in

@[simp]
theorem restrictAway_apply (D : EulerProductData K) (S : Set (HeightOneSpectrum (𝓞 K)))
    (I : (Ideal (𝓞 K))⁰) :
    D.restrictAway S I = if Ideal.IsPrimeTo (I : Ideal (𝓞 K)) S then D I else 0 := by
  classical
  -- The bundle's `CoeFun` coercion is the `toIdealArithmeticFunction` projection, so the goal is
  -- definitionally a statement about `IdealArithmeticFunction.supportedPart`. No simp lemma
  -- exposes that projection through `restrictAway`, so reduce to it once here and then argue
  -- entirely through the `supportedPart` interface.
  change IdealArithmeticFunction.supportedPart D.toIdealArithmeticFunction Sᶜ I = _
  by_cases hI : Ideal.IsPrimeTo (I : Ideal (𝓞 K)) S
  · have hI' : Ideal.IsPrimeTo (I : Ideal (𝓞 K)) (Sᶜ)ᶜ := by
      simpa only [compl_compl] using hI
    simpa only [hI, ↓reduceIte] using
      (IdealArithmeticFunction.supportedPart_apply_of_isPrimeTo_compl
        (f := D.toIdealArithmeticFunction) (S := Sᶜ) (A := I) hI')
  · have hI' : ¬ Ideal.IsPrimeTo (I : Ideal (𝓞 K)) (Sᶜ)ᶜ := by
      simpa only [compl_compl] using hI
    simpa only [hI, ↓reduceIte] using
      (IdealArithmeticFunction.supportedPart_apply_of_not_isPrimeTo_compl
        (f := D.toIdealArithmeticFunction) (S := Sᶜ) (A := I) hI')

end EulerProductData

end TauCeti
