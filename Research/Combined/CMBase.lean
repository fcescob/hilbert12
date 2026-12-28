import Hilbert12

/-! Complex multiplication via the finite product of translates of a Weierstrass difference.
The valuation is on the ambient field, with no topological relation to its complex norm. -/
noncomputable section
namespace TorsionFields.Combined
open Hilbert12 Hilbert12.CM
open scoped Classical NumberField

/-- A system of representatives for `M/L` with the zero representative fixed. -/
structure Reps (L M : PeriodPair) {ι : Type} [Zero ι] (t : ι → ℂ) : Prop where
  le : L.lattice ≤ M.lattice
  zero : t 0 = 0
  mem : ∀ i, t i ∈ M.lattice
  unique : ∀ i j, t i - t j ∈ L.lattice → i = j
  cover : ∀ z ∈ M.lattice, ∃ i, z - t i ∈ L.lattice

variable {L M : PeriodPair} {ι : Type} [Zero ι] {t : ι → ℂ}

lemma Reps.off (h : Reps L M t) {i : ι} (hi : i ≠ 0) : t i ∉ L.lattice :=
  fun hm => hi (h.unique i 0 (by rw [h.zero, sub_zero]; exact hm))

lemma Reps.shift (h : Reps L M t) {z : ℂ} (hz : z ∉ M.lattice) (i : ι) :
    z + t i ∉ L.lattice := by
  intro he
  exact hz (by simpa using M.lattice.sub_mem (h.le he) (h.mem i))

/-- A nonzero point of order two, on the universal cover. -/
def Half (L : PeriodPair) (a : ℂ) : Prop := a ∉ L.lattice ∧ 2 * a ∈ L.lattice

/-- Three distinct nonzero half-periods, specified without choosing a basis. -/
structure Frame (L : PeriodPair) (a b c : ℂ) : Prop where
  ha : Half L a
  hb : Half L b
  hc : Half L c
  ab : L.weierstrassP a ≠ L.weierstrassP b
  ac : L.weierstrassP a ≠ L.weierstrassP c
  bc : L.weierstrassP b ≠ L.weierstrassP c

/-- Integral Weierstrass equation with nonsingular reduction away from 2 and 3. -/
structure GoodCurve (V : ValuationSubring ℂ) (L : PeriodPair) : Prop where
  g₂ : V.valuation L.g₂ ≤ 1
  g₃ : V.valuation L.g₃ ≤ 1
  disc : V.valuation (latticeDiscriminant L) = 1
  two : V.valuation 2 = 1
  three : V.valuation 3 = 1

/-- A period lattice modeled by a fractional ideal, allowing a change of differential. -/
def IdealPeriods {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    (I : Fractional K) (s : ℂ) (L : PeriodPair) : Prop :=
  (L.lattice : Set ℂ) = (fun x : K => s * algebraMap K ℂ x) '' (I : Set K)

/-- The arithmetic prime is the centre of the valuation on the full integer ring. -/
def Centered {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    (V : ValuationSubring ℂ) (P : Ideal (𝓞 K)) : Prop :=
  ∀ x : 𝓞 K, V.valuation (algebraMap K ℂ (x : K)) < 1 ↔ x ∈ P

/-- The norm formula is used both to detect a point reducing to the origin and to
calculate arithmetic Frobenius on the quotient. -/
def NormLaw (L M : PeriodPair) {ι : Type} [Fintype ι] [Zero ι] (t : ι → ℂ) : Prop :=
  ∀ a z : ℂ, a ∉ M.lattice → z ∉ M.lattice →
    ∏ i, (L.weierstrassP (z + t i) - L.weierstrassP a) =
      (M.weierstrassP z - M.weierstrassP a) *
        ∏ i ∈ Finset.univ.erase (0 : ι), (L.weierstrassP (t i) - L.weierstrassP a)

end TorsionFields.Combined
