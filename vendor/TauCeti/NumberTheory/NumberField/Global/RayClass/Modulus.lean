/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.NumberTheory.NumberField.Global.RayClass.Modulus. -/
module

public import Mathlib
public import TauCeti.NumberTheory.NumberField.TotallyPositive
public import TauCeti.RingTheory.DedekindDomain.Ideal.Congruence
public import TauCeti.RingTheory.DedekindDomain.Ideal.UnitsAway
public import TauCeti.RingTheory.DedekindDomain.SInteger.Quotient

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField

open scoped nonZeroDivisors NumberField

namespace TauCeti.GlobalNumberFields

/-- A **modulus** of a number field `K`: a nonzero integral ideal of `𝓞 K` together with a finite
set of real infinite places.  Complex places never divide a modulus, which is why the infinite part
is a `Finset` of the subtype `{w : InfinitePlace K // w.IsReal}` rather than of all infinite
places. -/
structure Modulus (K : Type*) [Field K] [NumberField K] where
  /-- The finite part of the modulus: a nonzero integral ideal of `𝓞 K`. -/
  finitePart : Ideal (𝓞 K)
  /-- The finite part of a modulus is nonzero. -/
  finitePart_ne_bot : finitePart ≠ ⊥
  /-- The infinite part of the modulus: a finite set of real places of `K`. -/
  infinitePart : Finset {w : InfinitePlace K // w.IsReal}

variable {K : Type*} [Field K] [NumberField K]

namespace Modulus

theorem finitePart_ne_zero (𝔪 : Modulus K) : 𝔪.finitePart ≠ 0 := fun h ↦
  𝔪.finitePart_ne_bot (by rwa [Ideal.zero_eq_bot] at h)

/-- The residue ring of `𝓞 K` modulo the finite part of a modulus is finite, the finite part being
a nonzero ideal. -/
instance finite_quotient_finitePart (𝔪 : Modulus K) : Finite (𝓞 K ⧸ 𝔪.finitePart) :=
  Ring.HasFiniteQuotients.finiteQuotient 𝔪.finitePart_ne_bot

/-- The finite part of a modulus has nonzero absolute norm. -/
instance neZero_absNorm_finitePart (𝔪 : Modulus K) : NeZero (Ideal.absNorm 𝔪.finitePart) :=
  ⟨Ideal.absNorm_eq_zero_iff.not.mpr 𝔪.finitePart_ne_bot⟩

/-- **Divisibility of moduli**: `𝔪 ∣ 𝔫` when the finite part of `𝔪` divides that of `𝔫` and the
infinite part of `𝔪` is contained in that of `𝔫`, so that the congruence conditions imposed by
`𝔫` are the stronger ones. -/
instance : Dvd (Modulus K) :=
  ⟨fun 𝔪 𝔫 ↦ 𝔪.finitePart ∣ 𝔫.finitePart ∧ 𝔪.infinitePart ⊆ 𝔫.infinitePart⟩

/-- **Divisibility of moduli is componentwise.**  This is the introduction and elimination rule for
`𝔪 ∣ 𝔫`, so no proof of a divisibility statement, here or downstream, needs the
`Dvd (Modulus K)` instance body. -/
@[simp] theorem dvd_iff {𝔪 𝔫 : Modulus K} :
    𝔪 ∣ 𝔫 ↔ 𝔪.finitePart ∣ 𝔫.finitePart ∧ 𝔪.infinitePart ⊆ 𝔫.infinitePart :=
  Iff.rfl

/-- The **support** of a modulus: the finite set of height-one primes dividing its finite part. -/
noncomputable def support (𝔪 : Modulus K) : Finset (HeightOneSpectrum (𝓞 K)) :=
  (Ideal.finite_factors 𝔪.finitePart_ne_zero).toFinset

/-- **Membership in the support is divisibility of the finite part.**  This is the characterizing
theorem of `Modulus.support`; `Modulus.support_one` and `Modulus.support_mono` are derived from
it. -/
@[simp]
theorem mem_support_iff (𝔪 : Modulus K) (v : HeightOneSpectrum (𝓞 K)) :
    v ∈ 𝔪.support ↔ v.asIdeal ∣ 𝔪.finitePart :=
  Set.Finite.mem_toFinset _

/-- The support grows with the modulus. -/
theorem support_mono {𝔪 𝔫 : Modulus K} (h : 𝔪 ∣ 𝔫) : 𝔪.support ⊆ 𝔫.support := fun v hv ↦
  (mem_support_iff 𝔫 v).mpr (((mem_support_iff 𝔪 v).mp hv).trans (dvd_iff.mp h).1)

/-- The **exponent** of a finite place in a modulus: the multiplicity of `v` in the factorization
of the finite part. -/
noncomputable def exponent (𝔪 : Modulus K) (v : HeightOneSpectrum (𝓞 K)) : ℕ :=
  (Associates.mk v.asIdeal).count (Associates.mk 𝔪.finitePart).factors

/-- The exponent of a finite place is its multiplicity in the factorization of the finite part. -/
theorem exponent_def (m : Modulus K) (v : HeightOneSpectrum (RingOfIntegers K)) :
    m.exponent v = (Associates.mk v.asIdeal).count (Associates.mk m.finitePart).factors := by
  rw [exponent]

/-- The **trivial modulus**: unit finite part and no real places.  It imposes no condition, so its
ray class group is the ordinary class group. -/
def one (K : Type*) [Field K] [NumberField K] : Modulus K where
  finitePart := ⊤
  finitePart_ne_bot := top_ne_bot
  infinitePart := ∅

@[simp] theorem one_finitePart : (one K).finitePart = ⊤ := (rfl)

@[simp] theorem one_infinitePart : (one K).infinitePart = ∅ := (rfl)

/-- The trivial modulus has empty support: no height-one prime divides the unit ideal. -/
@[simp] theorem support_one : (one K).support = ∅ := by
  ext v
  rw [mem_support_iff, one_finitePart]
  simpa only [Finset.notMem_empty, iff_false, ← Ideal.one_eq_top] using v.prime.not_dvd_one

theorem one_dvd (𝔪 : Modulus K) : one K ∣ 𝔪 :=
  dvd_iff.mpr ⟨by rw [one_finitePart, ← Ideal.one_eq_top]; exact _root_.one_dvd _, by simp⟩

end Modulus

/-- **Multiplicative congruence to one modulo a modulus.**  An element `x` of `Kˣ` satisfies
`IsCongrOne 𝔪 x` when, at every prime `v` dividing the finite part of `𝔪`, the element `x - 1` is
divisible by `v ^ (𝔪.exponent v)` locally — equivalently `v.valuation K (x - 1)` is at most
`exp (-𝔪.exponent v)` — and `x` is positive at every real place selected by the infinite part.

This is a condition on `Kˣ`, not on `K`.  Zero is excluded because it generates no invertible
principal fractional ideal, so it has no ray class to contribute, while it would satisfy the empty
conditions imposed by the trivial modulus.  The condition is also not unqualified membership in
`1 + 𝔪.finitePart`, since `x` need not be an algebraic integer. -/
def IsCongrOne (𝔪 : Modulus K) (x : Kˣ) : Prop :=
  (∀ v : HeightOneSpectrum (𝓞 K), v.asIdeal ∣ 𝔪.finitePart →
      v.valuation K ((x : K) - 1) ≤ WithZero.exp (-(𝔪.exponent v : ℤ))) ∧
    ∀ w ∈ 𝔪.infinitePart, 0 < InfinitePlace.embedding_of_isReal w.property (x : K)

theorem isCongrOne_iff {𝔪 : Modulus K} {x : Kˣ} :
    IsCongrOne 𝔪 x ↔
      (∀ v : HeightOneSpectrum (𝓞 K), v.asIdeal ∣ 𝔪.finitePart →
          v.valuation K ((x : K) - 1) ≤ WithZero.exp (-(𝔪.exponent v : ℤ))) ∧
        ∀ w ∈ 𝔪.infinitePart, 0 < InfinitePlace.embedding_of_isReal w.property (x : K) :=
  Iff.rfl

/-- Multiplicative congruence is the finite ideal congruence together with the selected
real-place positivity conditions. -/
theorem isCongrOne_iff_mem_congruenceSubgroup_and_pos {𝔪 : Modulus K} {x : Kˣ} :
    IsCongrOne 𝔪 x ↔
      x ∈ Ideal.congruenceSubgroup 𝔪.finitePart K 𝔪.finitePart_ne_bot ∧
        ∀ w ∈ 𝔪.infinitePart, 0 < InfinitePlace.embedding_of_isReal w.property (x : K) := by
  simp only [isCongrOne_iff, Ideal.mem_congruenceSubgroup_iff, Modulus.exponent_def]

namespace IsCongrOne

variable {𝔪 : Modulus K} {x : Kˣ}

theorem valuation_sub_one_le (hx : IsCongrOne 𝔪 x) {v : HeightOneSpectrum (𝓞 K)}
    (hv : v.asIdeal ∣ 𝔪.finitePart) :
    v.valuation K ((x : K) - 1) ≤ WithZero.exp (-(𝔪.exponent v : ℤ)) := hx.1 v hv

theorem pos (hx : IsCongrOne 𝔪 x) {w : {w : InfinitePlace K // w.IsReal}}
    (hw : w ∈ 𝔪.infinitePart) : 0 < InfinitePlace.embedding_of_isReal w.property (x : K)
        := hx.2 w hw

/-- **An element congruent to one is a unit at the primes dividing the finite part.** -/
theorem valuation_eq_one (hx : IsCongrOne 𝔪 x) {v : HeightOneSpectrum (𝓞 K)}
    (hv : v.asIdeal ∣ 𝔪.finitePart) : v.valuation K (x : K) = 1 := by
  exact Ideal.valuation_eq_one_of_mem_congruenceSubgroup
    (isCongrOne_iff_mem_congruenceSubgroup_and_pos.mp hx).1 hv

/-- **Congruence is antitone in the modulus.**  An element congruent to one modulo the larger
modulus `𝔫` is congruent to one modulo every divisor `𝔪` of `𝔫`: the exponents can only have
shrunk and fewer real places are constrained. -/
theorem mono {𝔫 : Modulus K} (h : 𝔪 ∣ 𝔫) (hx : IsCongrOne 𝔫 x) : IsCongrOne 𝔪 x := by
  rw [isCongrOne_iff_mem_congruenceSubgroup_and_pos] at hx ⊢
  exact ⟨Ideal.congruenceSubgroup_antitone (Modulus.dvd_iff.mp h).1 hx.1,
    fun w hw ↦ hx.2 w ((Modulus.dvd_iff.mp h).2 hw)⟩

end IsCongrOne

/-- The subgroup of `Kˣ` of elements congruent to one modulo `𝔪`.  The ray of principal ideals is
generated by its image in the fractional ideals. -/
def congruenceSubgroup (𝔪 : Modulus K) : Subgroup Kˣ where
  carrier := {x | IsCongrOne 𝔪 x}
  one_mem' := by
    refine ⟨fun v _ ↦ ?_, fun w _ ↦ ?_⟩
    · simp
    · simp
  mul_mem' := by
    rintro x y hx hy
    simp only [Set.mem_ofPred_eq, isCongrOne_iff_mem_congruenceSubgroup_and_pos] at hx hy ⊢
    refine ⟨mul_mem hx.1 hy.1, fun w hw ↦ ?_⟩
    simpa only [Units.val_mul, map_mul] using mul_pos (hx.2 w hw) (hy.2 w hw)
  inv_mem' := by
    rintro x hx
    simp only [Set.mem_ofPred_eq, isCongrOne_iff_mem_congruenceSubgroup_and_pos] at hx ⊢
    refine ⟨inv_mem hx.1, fun w hw ↦ ?_⟩
    simpa only [Units.val_inv_eq_inv_val, map_inv₀] using inv_pos.mpr (hx.2 w hw)

@[simp] theorem mem_congruenceSubgroup {𝔪 : Modulus K} {x : Kˣ} :
    x ∈ congruenceSubgroup 𝔪 ↔ IsCongrOne 𝔪 x := Iff.rfl

/-- The subgroup of `Kˣ` of elements that are units at every prime dividing the finite part of the
modulus.  This is the domain of reduction to the residue units. -/
noncomputable abbrev primeToSubgroup (𝔪 : Modulus K) : Subgroup Kˣ :=
  (𝔪.support : Set (HeightOneSpectrum (𝓞 K)))ᶜ.unit K

@[simp↓] theorem mem_primeToSubgroup {𝔪 : Modulus K} {x : Kˣ} :
    x ∈ primeToSubgroup 𝔪 ↔
      ∀ v : HeightOneSpectrum (𝓞 K), v.asIdeal ∣ 𝔪.finitePart → v.valuation K (x : K) = 1 := by
  -- Mathlib has no S-unit membership lemma; unfold the defining valuation condition.
  change (∀ v ∉ (𝔪.support : Set (HeightOneSpectrum (𝓞 K)))ᶜ,
    v.valuation K (x : K) = 1) ↔ _
  simp only [Set.mem_compl_iff, Finset.mem_coe,
    not_not, Modulus.mem_support_iff]

/-- **Congruence to one implies being a unit at the finite part.**  This inclusion is what makes
the principal ideal of an element congruent to one prime to the modulus. -/
theorem congruenceSubgroup_le_primeToSubgroup (𝔪 : Modulus K) :
    congruenceSubgroup 𝔪 ≤ primeToSubgroup 𝔪 :=
  fun _ hx ↦ mem_primeToSubgroup.mpr fun v hv ↦ hx.valuation_eq_one (v := v) hv

/-- The units of `𝓞 K` congruent to one modulo `𝔪`.  Its index in `(𝓞 K)ˣ` is the unit correction
in the ray class number formula. -/
def unitsCongruenceSubgroup (𝔪 : Modulus K) : Subgroup (𝓞 K)ˣ :=
  (congruenceSubgroup 𝔪).comap (Units.map (algebraMap (𝓞 K) K).toMonoidHom)

@[simp] theorem mem_unitsCongruenceSubgroup {𝔪 : Modulus K} {u : (𝓞 K)ˣ} :
    u ∈ unitsCongruenceSubgroup 𝔪 ↔
      IsCongrOne 𝔪 (Units.map (algebraMap (𝓞 K) K).toMonoidHom u) := Iff.rfl

/-- The roots of unity congruent to one modulo `𝔪`. -/
def unitsCongruenceTorsion (𝔪 : Modulus K) : Subgroup (𝓞 K)ˣ :=
  unitsCongruenceSubgroup 𝔪 ⊓ NumberField.Units.torsion K

/-- The congruence torsion subgroup is the intersection of the congruence units and the roots of
unity. -/
theorem unitsCongruenceTorsion_def (𝔪 : Modulus K) :
    unitsCongruenceTorsion 𝔪 = unitsCongruenceSubgroup 𝔪 ⊓ NumberField.Units.torsion K := (rfl)

/-- A unit belongs to `unitsCongruenceTorsion 𝔪` if it is congruent to one modulo `𝔪` and
is a root of unity. -/
@[simp]
theorem mem_unitsCongruenceTorsion {𝔪 : Modulus K} {u : (𝓞 K)ˣ} :
    u ∈ unitsCongruenceTorsion 𝔪 ↔
      u ∈ unitsCongruenceSubgroup 𝔪 ∧ u ∈ NumberField.Units.torsion K :=
  Iff.rfl

/-- Congruence roots of unity form a subgroup of all roots of unity. -/
theorem unitsCongruenceTorsion_le_torsion (𝔪 : Modulus K) :
    unitsCongruenceTorsion 𝔪 ≤ NumberField.Units.torsion K := by
  rw [unitsCongruenceTorsion_def]
  exact inf_le_right

/-- `unitsCongruenceTorsion 𝔪` is finite, being a subgroup of the roots of unity. -/
instance (𝔪 : Modulus K) : Finite (unitsCongruenceTorsion 𝔪) :=
  Finite.of_injective _ (Subgroup.inclusion_injective (unitsCongruenceTorsion_le_torsion 𝔪))

/-- The image of an integer unit is a unit at every finite place, hence lies in
`primeToSubgroup 𝔪`. -/
theorem unitsMap_mem_primeToSubgroup (𝔪 : Modulus K) (u : (𝓞 K)ˣ) :
    Units.map (algebraMap (𝓞 K) K).toMonoidHom u ∈ primeToSubgroup 𝔪 := by
  refine mem_primeToSubgroup.mpr fun v _ ↦ ?_
  rw [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, valuation_of_algebraMap]
  refine intValuation_eq_one_iff.mpr fun hu ↦ v.isPrime.ne_top ?_
  exact Ideal.eq_top_of_isUnit_mem _ hu u.isUnit

/-- The inclusion of the integer units into the elements that are units at the finite part.  Its
composition with the residue-and-sign presentation is the unit obstruction in the ray class exact
sequence. -/
noncomputable def unitsToPrimeToSubgroup (𝔪 : Modulus K) :
    (𝓞 K)ˣ →* primeToSubgroup 𝔪 :=
  MonoidHom.codRestrict (Units.map (algebraMap (𝓞 K) K).toMonoidHom) _
    (unitsMap_mem_primeToSubgroup 𝔪)

@[simp] theorem coe_unitsToPrimeToSubgroup (𝔪 : Modulus K) (u : (𝓞 K)ˣ) :
    ((unitsToPrimeToSubgroup 𝔪 u : primeToSubgroup 𝔪) : Kˣ) =
      Units.map (algebraMap (𝓞 K) K).toMonoidHom u := by
  rw [unitsToPrimeToSubgroup, MonoidHom.codRestrict_apply]

/-- **The trivial modulus imposes no condition.**  Its finite part is the unit ideal, which no
prime divides, and its infinite part is empty. -/
@[simp] theorem isCongrOne_one (x : Kˣ) : IsCongrOne (Modulus.one K) x :=
  ⟨fun v hv ↦ False.elim <| v.prime.not_dvd_one (by
      simpa only [Modulus.one_finitePart, ← Ideal.one_eq_top] using hv),
    fun w hw ↦ absurd hw (by simp)⟩

/-- **The group of fractional ideals prime to a modulus**: the invertible fractional ideals whose
multiplicity vanishes at every prime dividing the finite part.  There is one such group, the one
built away from a finite set of primes. -/
noncomputable abbrev idealsPrimeTo (𝔪 : Modulus K) :
    Subgroup (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  NumberFieldArithmetic.idealsAway K 𝔪.support

/-- Coprimality of a nonzero integral ideal to a modulus: it is prime to the support, that is, to
the finite part.  This is the membership predicate of `integralIdealsPrimeTo`. -/
def Modulus.IsCoprimeTo (𝔪 : Modulus K) (I : Ideal (𝓞 K)) : Prop :=
  Ideal.IsPrimeTo I (𝔪.support : Set (HeightOneSpectrum (𝓞 K)))

theorem Modulus.isCoprimeTo_iff {𝔪 : Modulus K} {I : Ideal (𝓞 K)} :
    𝔪.IsCoprimeTo I ↔ I ≠ ⊥ ∧ ∀ v ∈ 𝔪.support, ¬ v.asIdeal ∣ I := Ideal.isPrimeTo_iff

/-- **A divisor of a principal ideal with a generator prime to the modulus is prime to the
modulus.** -/
theorem Modulus.isCoprimeTo_of_dvd_span_singleton {m : Modulus K} {J : Ideal (𝓞 K)}
    {a : 𝓞 K} {x : Kˣ} (hxa : (x : K) = a) (hx : x ∈ primeToSubgroup m)
    (hdvd : J ∣ Ideal.span {a}) : m.IsCoprimeTo J := by
  have hJ : J ≠ ⊥ := by
    rintro rfl
    obtain ⟨I, hI⟩ := hdvd
    rw [Ideal.bot_mul] at hI
    exact x.ne_zero (by rw [hxa, Ideal.span_singleton_eq_bot.mp hI]; simp)
  refine Modulus.isCoprimeTo_iff.mpr ⟨hJ, fun v hv hvJ ↦ ?_⟩
  have hmem : a ∈ v.asIdeal := Ideal.dvd_span_singleton.mp (hvJ.trans hdvd)
  have hlt : v.valuation K (x : K) < 1 := by
    rw [hxa]
    exact (valuation_lt_one_iff_mem (K := K) v a).mpr hmem
  exact absurd (mem_primeToSubgroup.mp hx v ((Modulus.mem_support_iff m v).mp hv)) hlt.ne

/-- **Being prime to the modulus is comaximality with its finite part.**  A prime dividing both `I`
and the finite part is exactly a prime of the support dividing `I`, and such a prime exists as soon
as `I` and the finite part fail to generate the unit ideal. -/
theorem Modulus.isCoprimeTo_iff_sup_eq_top {𝔪 : Modulus K} {I : Ideal (𝓞 K)} :
    𝔪.IsCoprimeTo I ↔ I ≠ ⊥ ∧ I ⊔ 𝔪.finitePart = ⊤ := by
  rw [isCoprimeTo_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h v hv hdvd ↦ ?_⟩
  · refine Ideal.isCoprime_iff_sup_eq.mp (Ideal.coprime_of_no_prime_ge fun 𝔭 h𝔭I h𝔭m h𝔭 ↦ ?_)
    have h𝔭bot : 𝔭 ≠ ⊥ := fun hbot ↦ 𝔪.finitePart_ne_bot (le_bot_iff.mp (hbot ▸ h𝔭m))
    exact h ⟨𝔭, h𝔭, h𝔭bot⟩ ((mem_support_iff _ _).mpr (Ideal.dvd_iff_le.mpr h𝔭m))
      (Ideal.dvd_iff_le.mpr h𝔭I)
  · refine v.isPrime.ne_top (top_le_iff.mp ?_)
    rw [← h]
    exact sup_le (Ideal.le_of_dvd hdvd) (Ideal.le_of_dvd ((mem_support_iff _ _).mp hv))

/-- **The monoid of nonzero integral ideals prime to a modulus.**  There is one such monoid, the
one built away from a finite set of primes; its membership predicate is `Modulus.IsCoprimeTo`. -/
noncomputable abbrev integralIdealsPrimeTo (𝔪 : Modulus K) : Submonoid (Ideal (𝓞 K)) :=
  NumberFieldArithmetic.integralIdealsAway (R := 𝓞 K) 𝔪.support

theorem Modulus.mem_integralIdealsPrimeTo {𝔪 : Modulus K} {I : Ideal (𝓞 K)} :
    I ∈ integralIdealsPrimeTo 𝔪 ↔ 𝔪.IsCoprimeTo I :=
  NumberFieldArithmetic.mem_integralIdealsAway_iff.trans Modulus.isCoprimeTo_iff.symm

end TauCeti.GlobalNumberFields
