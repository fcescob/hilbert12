/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.NumberTheory.ArithmeticDirichletSeries.Weight. -/
module

public import Mathlib
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.NormCoeff
public import TauCeti.RingTheory.DedekindDomain.Ideal.Away

public section

namespace TauCeti

open NumberField IsDedekindDomain nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

/-- A **multiplicative ideal weight** on a number field `K`: a completely multiplicative
complex-valued function on *all* integral ideals of `𝓞 K`, packaged as a monoid-with-zero
homomorphism `Ideal (𝓞 K) →*₀ ℂ`, which kills only finitely many height-one primes.

Being a `→*₀` forces the value `0` at the zero ideal `⊥` and the value `1` at `⊤`; the
finiteness condition is what makes the associated Euler product have finitely many bad local
factors. This carrier is *degree one*: its value at a prime power `𝔭 ^ n` is forced to be
`χ 𝔭 ^ n`, so it excludes the ideal Möbius function and any coefficient system whose
prime-power values are independent local data. -/
structure MultiplicativeIdealWeight (K : Type*) [Field K] [NumberField K] where
  /-- The underlying completely multiplicative map on all integral ideals. -/
  toMonoidWithZeroHom : Ideal (𝓞 K) →*₀ ℂ
  /-- Only finitely many height-one primes are killed. -/
  finite_setOf_apply_eq_zero :
    {𝔭 : HeightOneSpectrum (𝓞 K) | toMonoidWithZeroHom 𝔭.asIdeal = 0}.Finite

namespace MultiplicativeIdealWeight

instance : FunLike (MultiplicativeIdealWeight K) (Ideal (𝓞 K)) ℂ where
  coe χ := χ.toMonoidWithZeroHom
  coe_injective χ ψ h := by
    cases χ; cases ψ
    congr 1
    exact DFunLike.coe_injective h

instance : MonoidWithZeroHomClass (MultiplicativeIdealWeight K) (Ideal (𝓞 K)) ℂ where
  map_zero χ := χ.toMonoidWithZeroHom.map_zero
  map_one χ := χ.toMonoidWithZeroHom.map_one
  map_mul χ := χ.toMonoidWithZeroHom.map_mul

@[ext]
theorem ext {χ ψ : MultiplicativeIdealWeight K} (h : ∀ I, χ I = ψ I) : χ = ψ :=
  DFunLike.ext _ _ h

/-- **The zero-ideal law.** Every multiplicative ideal weight kills the zero ideal, so no
weight is the everywhere-one function on all ideals. -/
@[simp]
theorem apply_bot (χ : MultiplicativeIdealWeight K) : χ ⊥ = 0 := map_zero χ

@[simp]
theorem apply_top (χ : MultiplicativeIdealWeight K) : χ ⊤ = 1 := by
  simpa using map_one χ

/-- The **bad primes** of an ideal weight: the height-one primes it kills. This is a derived,
canonically determined accessor, not extra data. -/
def badPrimes (χ : MultiplicativeIdealWeight K) : Set (HeightOneSpectrum (𝓞 K)) :=
  {𝔭 | χ 𝔭.asIdeal = 0}

@[simp]
theorem mem_badPrimes {χ : MultiplicativeIdealWeight K} {𝔭 : HeightOneSpectrum (𝓞 K)} :
    𝔭 ∈ χ.badPrimes ↔ χ 𝔭.asIdeal = 0 := Iff.rfl

theorem finite_badPrimes (χ : MultiplicativeIdealWeight K) : χ.badPrimes.Finite :=
  χ.finite_setOf_apply_eq_zero

/-- An ideal is **good** for `χ` when it is prime to the bad primes of `χ`. In particular a
good ideal is nonzero, even when `χ` has no bad primes at all. -/
abbrev IsGood (χ : MultiplicativeIdealWeight K) (I : Ideal (𝓞 K)) : Prop :=
  Ideal.IsPrimeTo I χ.badPrimes

/-- **A completely multiplicative ideal weight is nonzero exactly on the good ideals.** Thus the
good ideals are precisely the nonvanishing locus of the weight. -/
theorem apply_ne_zero_iff_isGood (χ : MultiplicativeIdealWeight K) (I : Ideal (𝓞 K)) :
    χ I ≠ 0 ↔ χ.IsGood I := by
  constructor
  · intro h
    apply Ideal.isPrimeTo_iff.mpr
    constructor
    · exact fun hbot ↦ h (by simp [hbot])
    · intro 𝔭 h𝔭 ⟨J, hJ⟩
      apply h
      rw [hJ, map_mul, mem_badPrimes.mp h𝔭, zero_mul]
  · intro hI
    refine hI.induction_on (by simp) fun 𝔭 J h𝔭 _ ih ↦ ?_
    exact (map_mul χ _ _).trans_ne (mul_ne_zero h𝔭 ih)

theorem apply_eq_zero_iff_not_isGood (χ : MultiplicativeIdealWeight K) (I : Ideal (𝓞 K)) :
    χ I = 0 ↔ ¬ χ.IsGood I := by
  rw [← not_ne_iff, χ.apply_ne_zero_iff_isGood]

section Operations

variable {S : Set (HeightOneSpectrum (𝓞 K))}

open scoped Classical in

/-- The **indicator weight** of a finite set `S` of height-one primes: the value is `1` on the
ideals prime to `S` and `0` elsewhere. Its bad primes are exactly `S`, and `ofBadPrimes ∅` is
the trivial weight `1`. -/
noncomputable def ofBadPrimes (S : Set (HeightOneSpectrum (𝓞 K))) (hS : S.Finite) :
    MultiplicativeIdealWeight K where
  toMonoidWithZeroHom :=
    { toFun I := if Ideal.IsPrimeTo I S then 1 else 0
      map_zero' := by simp
      map_one' := by simp [Ideal.one_eq_top]
      map_mul' I J := by
        by_cases h : Ideal.IsPrimeTo (I * J) S
        · simp [h, (Ideal.isPrimeTo_mul_iff.mp h).1, (Ideal.isPrimeTo_mul_iff.mp h).2]
        · rcases not_and_or.mp (fun hc ↦ h (Ideal.isPrimeTo_mul_iff.mpr hc)) with h' | h' <;>
            simp [h, h'] }
  finite_setOf_apply_eq_zero := by
    convert hS using 1
    ext 𝔭
    simp

open scoped Classical in

/-- Defining equation of `TauCeti.MultiplicativeIdealWeight.ofBadPrimes`; its body is not
exposed. -/
@[simp]
theorem ofBadPrimes_apply (hS : S.Finite) (I : Ideal (𝓞 K)) :
    ofBadPrimes S hS I = if Ideal.IsPrimeTo I S then 1 else 0 := (rfl)

/-- The pointwise product of two multiplicative ideal weights. -/
noncomputable instance : Mul (MultiplicativeIdealWeight K) where
  mul χ ψ :=
    { toMonoidWithZeroHom := χ.toMonoidWithZeroHom * ψ.toMonoidWithZeroHom
      finite_setOf_apply_eq_zero := by
        refine (χ.finite_badPrimes.union ψ.finite_badPrimes).subset fun 𝔭 h𝔭 ↦ ?_
        -- the product of two `→*₀` is built from the product of the underlying `→*`, so the
        -- value of the product is computed by `MonoidHom.mul_apply`
        have hzero : χ 𝔭.asIdeal * ψ 𝔭.asIdeal = 0 :=
          (MonoidHom.mul_apply χ.toMonoidWithZeroHom.toMonoidHom
            ψ.toMonoidWithZeroHom.toMonoidHom 𝔭.asIdeal).symm.trans h𝔭
        exact mul_eq_zero.mp hzero }

@[simp]
theorem mul_apply (χ ψ : MultiplicativeIdealWeight K) (I : Ideal (𝓞 K)) :
    (χ * ψ) I = χ I * ψ I := (rfl)

/-- The trivial multiplicative ideal weight. -/
noncomputable instance : One (MultiplicativeIdealWeight K) where
  one :=
    { toMonoidWithZeroHom := 1
      finite_setOf_apply_eq_zero := by
        refine Set.finite_empty.subset fun 𝔭 h𝔭 ↦ ?_
        exact 𝔭.ne_bot (MonoidWithZeroHom.one_apply_eq_zero_iff.mp h𝔭) }

/-- The trivial weight is the indicator of the nonzero ideals. -/
@[simp]
theorem one_apply (I : Ideal (𝓞 K)) :
    (1 : MultiplicativeIdealWeight K) I = if I = ⊥ then 0 else 1 :=
  MonoidWithZeroHom.one_apply_def I

@[simp]
theorem badPrimes_one : (1 : MultiplicativeIdealWeight K).badPrimes = ∅ := by
  ext 𝔭
  simp [badPrimes, TauCeti.MultiplicativeIdealWeight.one_apply, 𝔭.ne_bot]

@[simp]
theorem badPrimes_mul (χ ψ : MultiplicativeIdealWeight K) :
    (χ * ψ).badPrimes = χ.badPrimes ∪ ψ.badPrimes := by
  ext 𝔭
  simp [badPrimes, mul_eq_zero]

/-- The pointwise product of multiplicative ideal weights, with the trivial weight as unit. It is
not the Dirichlet convolution of ideal arithmetic functions, which is
`TauCeti.IdealArithmeticFunction.convolution`. -/
noncomputable instance : CommMonoid (MultiplicativeIdealWeight K) where
  mul_assoc χ ψ ω := by ext I; simp [mul_assoc]
  one_mul χ := by
    ext I
    rcases eq_or_ne I ⊥ with rfl | hI
    · simp
    · simp [TauCeti.MultiplicativeIdealWeight.one_apply, hI]
  mul_one χ := by
    ext I
    rcases eq_or_ne I ⊥ with rfl | hI
    · simp
    · simp [TauCeti.MultiplicativeIdealWeight.one_apply, hI]
  mul_comm χ ψ := by ext I; simp [mul_comm]

/-- A positive power of a weight is computed pointwise. The exponent must be nonzero: `χ ^ 0` is
the trivial weight, which vanishes at `⊥`, while `χ ⊥ ^ 0 = 1`. -/
@[simp]
theorem pow_apply (χ : MultiplicativeIdealWeight K) {n : ℕ} (hn : n ≠ 0) (I : Ideal (𝓞 K)) :
    (χ ^ n) I = χ I ^ n := by
  induction n with
  | zero => exact absurd rfl hn
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | h
    · rw [zero_add, pow_one, pow_one]
    · rw [pow_succ, pow_succ, TauCeti.MultiplicativeIdealWeight.mul_apply, ih h]

/-- **Restriction away from a finite set of primes**: `χ` is left unchanged on the ideals prime
to `S` and set to `0` on the others. -/
noncomputable def restrictAway (χ : MultiplicativeIdealWeight K)
    (S : Set (HeightOneSpectrum (𝓞 K))) (hS : S.Finite) : MultiplicativeIdealWeight K :=
  χ * ofBadPrimes S hS

open scoped Classical in

@[simp]
theorem restrictAway_apply (χ : MultiplicativeIdealWeight K) (hS : S.Finite) (I : Ideal (𝓞 K)) :
    χ.restrictAway S hS I = if Ideal.IsPrimeTo I S then χ I else 0 := by
  by_cases h : Ideal.IsPrimeTo I S <;> simp [restrictAway, ofBadPrimes_apply, h]

/-- Restricting the trivial weight away from `S` gives the indicator weight of ideals prime to
every prime in `S`. -/
@[simp]
theorem one_restrictAway (hS : S.Finite) :
    (1 : MultiplicativeIdealWeight K).restrictAway S hS = ofBadPrimes S hS :=
  one_mul _

/-- A weight **is trivial on its good ideals** when it takes the value `1` at every ideal prime
to its bad primes; equivalently it is a norm twist on its good ideals with parameter `0`
(`TauCeti.MultiplicativeIdealWeight.isNormTwistOnGood_zero_iff`). -/
def IsTrivialOnGood (χ : MultiplicativeIdealWeight K) : Prop :=
  ∀ I : Ideal (𝓞 K), χ.IsGood I → χ I = 1

/-- A weight trivial on its good ideals takes the value `1` at each of them. -/
@[simp]
theorem IsTrivialOnGood.apply_eq_one {χ : MultiplicativeIdealWeight K} (h : χ.IsTrivialOnGood)
    {I : Ideal (𝓞 K)} (hI : χ.IsGood I) : χ I = 1 :=
  h I hI

/-- The trivial weight is trivial on its good ideals, which are all the nonzero ideals. -/
theorem isTrivialOnGood_one : (1 : MultiplicativeIdealWeight K).IsTrivialOnGood :=
  fun _ hI ↦ by rw [TauCeti.MultiplicativeIdealWeight.one_apply]; simp [hI.ne_bot]

end Operations

/-- The ideal arithmetic function underlying an ideal weight: its restriction to the nonzero
ideals. -/
def toIdealArithmeticFunction (χ : MultiplicativeIdealWeight K) : IdealArithmeticFunction K :=
  IdealArithmeticFunction.restrict χ

@[simp]
theorem toIdealArithmeticFunction_apply (χ : MultiplicativeIdealWeight K) (I : (Ideal (𝓞 K))⁰) :
    χ.toIdealArithmeticFunction I = χ I :=
  IdealArithmeticFunction.restrict_apply _ I

/-- The ideal arithmetic function underlying a completely multiplicative ideal weight is
multiplicative on relatively prime ideals. -/
theorem isMultiplicative_toIdealArithmeticFunction (χ : MultiplicativeIdealWeight K) :
    χ.toIdealArithmeticFunction.IsMultiplicative := by
  constructor <;> simp

@[simp]
theorem toIdealArithmeticFunction_one :
    (1 : MultiplicativeIdealWeight K).toIdealArithmeticFunction = 1 := by
  ext I
  have hI : (I : Ideal (𝓞 K)) ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp I.property
  simp [TauCeti.MultiplicativeIdealWeight.one_apply, hI]

end MultiplicativeIdealWeight

/-- A **unitary ideal weight**: a multiplicative ideal weight whose values have modulus `1`
away from its bad primes. Finite-order Hecke characters land here
(`TauCeti.UnitaryIdealWeight.ofPowEqOne`), and so do the purely imaginary norm twists
(`TauCeti.UnitaryIdealWeight.normTwist`); a norm twist with `Re z ≠ 0` does not
(`TauCeti.UnitaryIdealWeight.norm_normTwist_apply_ne_one`). -/
abbrev UnitaryIdealWeight (K : Type*) [Field K] [NumberField K] : Type _ :=
  {χ : MultiplicativeIdealWeight K //
    ∀ 𝔭 : HeightOneSpectrum (𝓞 K), 𝔭 ∉ χ.badPrimes → ‖χ 𝔭.asIdeal‖ = 1}

namespace UnitaryIdealWeight

/-- **A unitary weight has modulus one on every good ideal**, extending its defining condition
from good primes to the entire good-ideal locus. -/
theorem norm_eq_one (χ : UnitaryIdealWeight K) {I : Ideal (𝓞 K)} (hI : χ.val.IsGood I) :
    ‖χ.val I‖ = 1 := by
  refine hI.induction_on (by simp) fun 𝔭 J h𝔭 _ ih ↦ ?_
  rw [map_mul, norm_mul, χ.property 𝔭 h𝔭, ih, one_mul]

/-- **A unitary weight is bounded by one on every ideal.** The bound is unconditional: it carries
no goodness hypothesis, so a comparison indexed by all of `(Ideal (𝓞 K))⁰` can apply it termwise.
`norm_eq_one` is sharper where it applies, but obliges the caller to split that index type first;
this is the form a convergence estimate wants. -/
theorem norm_le_one (χ : UnitaryIdealWeight K) (I : Ideal (𝓞 K)) : ‖χ.val I‖ ≤ 1 := by
  by_cases hI : χ.val.IsGood I
  · exact (norm_eq_one χ hI).le
  · rw [(MultiplicativeIdealWeight.apply_eq_zero_iff_not_isGood χ.val I).mpr hI, norm_zero]
    exact zero_le_one

end UnitaryIdealWeight

/-- A weight trivial on its good ideals is unitary, so it is bounded by one on every ideal
(`TauCeti.UnitaryIdealWeight.norm_le_one`). -/
theorem MultiplicativeIdealWeight.IsTrivialOnGood.norm_apply_le_one
    {χ : MultiplicativeIdealWeight K} (h : χ.IsTrivialOnGood) {I : Ideal (𝓞 K)} : ‖χ I‖ ≤ 1 :=
  UnitaryIdealWeight.norm_le_one
    ⟨χ, fun _ h𝔭 ↦ by rw [h.apply_eq_one (Ideal.isPrimeTo_asIdeal_iff.mpr h𝔭), norm_one]⟩ I

namespace UnitaryIdealWeight

/-- The trivial weight is unitary. -/
noncomputable instance : One (UnitaryIdealWeight K) :=
  ⟨1, fun 𝔭 _ ↦ by simp [MultiplicativeIdealWeight.one_apply, 𝔭.ne_bot]⟩

@[simp]
theorem val_one : (1 : UnitaryIdealWeight K).val = 1 := rfl

/-- The pointwise product of unitary weights is unitary. -/
noncomputable instance : Mul (UnitaryIdealWeight K) where
  mul χ ψ :=
    ⟨χ.val * ψ.val, fun 𝔭 h𝔭 ↦ by
      rw [MultiplicativeIdealWeight.badPrimes_mul, Set.mem_union, not_or] at h𝔭
      rw [TauCeti.MultiplicativeIdealWeight.mul_apply, norm_mul, χ.property 𝔭 h𝔭.1,
          ψ.property 𝔭 h𝔭.2,
        one_mul]⟩

@[simp]
theorem val_mul (χ ψ : UnitaryIdealWeight K) : (χ * ψ).val = χ.val * ψ.val := rfl

/-- Pointwise multiplication makes the unitary weights a commutative monoid. -/
noncomputable instance : CommMonoid (UnitaryIdealWeight K) where
  mul_assoc χ ψ ω := Subtype.ext (by simp only [val_mul]; exact mul_assoc _ _ _)
  one_mul χ := Subtype.ext (by simp only [val_mul, val_one]; exact one_mul _)
  mul_one χ := Subtype.ext (by simp only [val_mul, val_one]; exact mul_one _)
  mul_comm χ ψ := Subtype.ext (by simp only [val_mul]; exact mul_comm _ _)

@[simp]
theorem val_pow (χ : UnitaryIdealWeight K) (n : ℕ) : (χ ^ n).val = χ.val ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, val_one]
  | succ n ih => rw [pow_succ, pow_succ, val_mul, ih]

/-- The ideal arithmetic function underlying a unitary weight: the restriction of the
underlying multiplicative weight to the nonzero ideals. -/
def toIdealArithmeticFunction (χ : UnitaryIdealWeight K) : IdealArithmeticFunction K :=
  χ.val.toIdealArithmeticFunction

@[simp]
theorem toIdealArithmeticFunction_apply (χ : UnitaryIdealWeight K) (I : (Ideal (𝓞 K))⁰) :
    χ.toIdealArithmeticFunction I = χ.val I :=
  MultiplicativeIdealWeight.toIdealArithmeticFunction_apply χ.val I

/-- The ideal arithmetic function of a unitary weight agrees with that of its underlying
multiplicative weight. -/
theorem toIdealArithmeticFunction_eq_val (χ : UnitaryIdealWeight K) :
    χ.toIdealArithmeticFunction = χ.val.toIdealArithmeticFunction := (rfl)

/-- The trivial unitary weight restricts to the constant-one ideal arithmetic function. -/
@[simp]
theorem toIdealArithmeticFunction_one :
    (1 : UnitaryIdealWeight K).toIdealArithmeticFunction = 1 := by
  rw [toIdealArithmeticFunction, val_one,
    MultiplicativeIdealWeight.toIdealArithmeticFunction_one]

end UnitaryIdealWeight

end TauCeti
