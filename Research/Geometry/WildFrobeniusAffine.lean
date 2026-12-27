import Research.Geometry.Base
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.AlgebraicGeometry.Quotient.FiniteGroup.Glued.Basic

/-! Divisibility detected by integral lifts on a reduced collection of fibres.
The dual of a nonzero ideal is used in place of a local uniformizer. -/
noncomputable section
namespace TorsionFields.Geometry.CMModel.Wild
open IsDedekindDomain PrimeSpectrum

variable {R A : Type} [CommRing R] [CommRing A]

/-- Torsion freeness, with the coefficient homomorphism specified explicitly. -/
def RegularScalars (f : R →+* A) : Prop :=
  ∀ a : R, a ≠ 0 → Function.Injective fun b : A ↦ f a * b

variable {f : R →+* A}

lemma regularScalars_of_flat [IsDomain R] (hf : f.Flat) : RegularScalars f := by
  let := f.toAlgebra
  have : Module.Flat R A := hf
  intro a ha
  change Function.Injective fun b : A ↦ (algebraMap R A) a * b
  simpa only [Algebra.smul_def] using (smul_right_injective A ha)

private lemma dual_ideal [IsDedekindDomain R] {P : Ideal R} (hp : P ≠ ⊥) :
    ∃ (a : R) (J : Ideal R), a ≠ 0 ∧ P * J = Ideal.span {a} := by
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp
  obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem P).mpr ha)
  exact ⟨a, J, ha0, hJ.symm⟩

private lemma mul_dual {P J : Ideal R} {a : R} (hJ : P * J = Ideal.span {a})
    {b : A} (hb : b ∈ P.map f) {j : R} (hj : j ∈ J) :
    ∃ z, f a * z = f j * b := by
  have h := Ideal.mul_mem_mul hb (Ideal.mem_map_of_mem f hj)
  rw [← Ideal.map_mul, hJ, Ideal.map_span, Set.image_singleton, mul_comm,
    Ideal.mem_span_singleton] at h
  exact h.imp fun _ he ↦ he.symm

private lemma mem_mul_of_dual (hf : RegularScalars f) {P J I : Ideal R}
    {a : R} (ha : a ≠ 0) (hJ : P * J = Ideal.span {a}) {b : A}
    (h : ∀ j ∈ J, ∃ z ∈ I.map f, f a * z = f j * b) : b ∈ (P * I).map f := by
  have hm : f a * b ∈ Ideal.span {f a} * (P * I).map f := by
    have hmem : a ∈ P * J := hJ.symm ▸ (Ideal.subset_span (s := {a}) rfl)
    refine Submodule.mul_induction_on (C := fun x ↦ f x * b ∈ Ideal.span {f a} *
      (P * I).map f) hmem ?_ ?_
    · intro p hp j hj
      obtain ⟨z, hz, he⟩ := h j hj
      rw [Ideal.mem_span_singleton_mul, Ideal.map_mul]
      refine ⟨f p * z, Ideal.mul_mem_mul (Ideal.mem_map_of_mem f hp) hz, ?_⟩
      rw [map_mul, mul_assoc, mul_left_comm, he]
    · intro x y hx hy
      rw [map_add, add_mul]
      exact Ideal.add_mem _ hx hy
  obtain ⟨z, hz, he⟩ := Ideal.mem_span_singleton_mul.mp hm
  exact hf a ha he ▸ hz

/-- The good reductions of `b` are points of the fibre admitting an integral
lift at which the value of `b` is divisible by the *whole* ideal `I`.
The lift ring need not be noetherian, nor unramified. -/
def goodReductions (f : R →+* A) (I : Ideal R) (b : A) (w : HeightOneSpectrum R) :
    Set (PrimeSpectrum A) :=
  {x | (comap f x).asIdeal = w.asIdeal ∧
    ∃ (D : Type) (_ : CommRing D) (e : A →+* D) (t : PrimeSpectrum D),
      RegularScalars (e.comp f) ∧ comap e t = x ∧ e b ∈ I.map (e.comp f)}

private lemma mem_prime_of_dense {I : Ideal R} {b : A} {w : HeightOneSpectrum R}
    (hw : I ≤ w.asIdeal) (hred : (w.asIdeal.map f).IsRadical)
    (hd : zeroLocus (w.asIdeal.map f : Set A) ⊆ closure (goodReductions f I b w)) :
    b ∈ w.asIdeal.map f := by
  rw [← hred.radical, ← vanishingIdeal_zeroLocus_eq_radical, mem_vanishingIdeal]
  have hs : closure (goodReductions f I b w) ⊆ zeroLocus {b} := by
    refine closure_minimal ?_ (isClosed_zeroLocus _)
    rintro x ⟨hx, D, _, e, t, _, rfl, he⟩
    exact Set.singleton_subset_iff.mpr ((Ideal.map_le_iff_le_comap.mpr
      (show I ≤ Ideal.comap (e.comp f) t.asIdeal from hw.trans hx.ge)) he)
  intro x hx
  exact hs (hd hx) (Set.mem_singleton b)

variable [IsDedekindDomain R]

/-- Strip one prime factor at a time, retaining all other factors (including
repetitions). This handles every ramification index and any number of primes. -/
theorem mem_map_of_dense (hf : RegularScalars f) {I : Ideal R} (hI : I ≠ ⊥) {b : A}
    (hred : ∀ w : HeightOneSpectrum R, I ≤ w.asIdeal → (w.asIdeal.map f).IsRadical)
    (hd : ∀ w : HeightOneSpectrum R, I ≤ w.asIdeal →
      zeroLocus (w.asIdeal.map f : Set A) ⊆ closure (goodReductions f I b w)) :
    b ∈ I.map f := by
  induction I using UniqueFactorizationMonoid.induction_on_prime generalizing b with
  | h₁ => exact (hI rfl).elim
  | h₂ I h => rw [Ideal.isUnit_iff.mp h, Ideal.map_top]; trivial
  | h₃ I P hI0 hp ih =>
    let w : HeightOneSpectrum R := ⟨P, Ideal.isPrime_of_prime hp, hp.ne_zero⟩
    have hw : P * I ≤ w.asIdeal := Ideal.mul_le_left
    have hb : b ∈ P.map f := mem_prime_of_dense (w := w) (b := b) (f := f)
      hw (hred w hw) (hd w hw)
    obtain ⟨a, J, ha, hJ⟩ := dual_ideal (P := P) hp.ne_zero
    refine mem_mul_of_dual hf ha hJ fun j hj ↦ ?_
    obtain ⟨z, he⟩ := mul_dual hJ hb hj
    refine ⟨z, ih hI0 (b := z) (fun u hu ↦ hred u (Ideal.mul_le_right.trans hu)) ?_, he⟩
    intro u hu
    refine (hd u (Ideal.mul_le_right.trans hu)).trans (closure_mono ?_)
    rintro x ⟨hx, D, _, e, t, ht, ht', hval⟩
    refine ⟨hx, D, inferInstance, e, t, ht, ht', ?_⟩
    have hh := Ideal.mul_mem_mul (Ideal.mem_map_of_mem (e.comp f) hj) hval
    rw [← Ideal.map_mul, ← mul_assoc, mul_comm J, hJ, Ideal.map_mul,
      Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton_mul] at hh
    obtain ⟨d, hd', hd''⟩ := hh
    have he' : (e.comp f) a * e z = (e.comp f) j * e b := by
      simpa only [map_mul, RingHom.comp_apply] using congrArg e he
    exact ht a ha (hd''.trans he'.symm) ▸ hd'

/-- Invariants are saturated for every nonzero ideal of the Dedekind base.
There is no averaging and no assumption on the group order. -/
theorem invariants_mem_map_iff {G : Type*} [Monoid G] [MulSemiringAction G A]
    (i : R →+* FixedPoints.subring A G)
    (hi : RegularScalars ((FixedPoints.subring A G).subtype.comp i))
    {I : Ideal R} (hI : I ≠ ⊥) (b : FixedPoints.subring A G) :
    b ∈ I.map i ↔ (b : A) ∈ I.map ((FixedPoints.subring A G).subtype.comp i) := by
  let c := (FixedPoints.subring A G).subtype
  constructor
  · intro hb
    rw [← Ideal.map_map]
    exact Ideal.mem_map_of_mem c hb
  intro hb
  have hi' : RegularScalars i := by
    intro a ha x y h
    apply Subtype.ext
    apply hi a ha
    change c (i a) * c x = c (i a) * c y
    rw [← map_mul, ← map_mul]
    exact congrArg c h
  obtain ⟨a, J, ha, hJ⟩ := dual_ideal hI
  suffices b ∈ (I * 1).map i by rwa [mul_one] at this
  refine mem_mul_of_dual hi' ha hJ fun j hj ↦ ?_
  obtain ⟨z, hz⟩ := mul_dual hJ hb hj
  have hz' : z ∈ FixedPoints.subring A G := by
    intro g
    apply hi a ha
    change (i a : A) * (g • z) = (i a : A) * z
    rw [← (i a).property g, ← smul_mul', (i a).property g]
    change g • ((i a : A) * z) = (i a : A) * z
    change (i a : A) * z = (i j : A) * (b : A) at hz
    rw [hz, smul_mul', (i j).property g, b.property g]
  refine ⟨⟨z, hz'⟩, ?_, Subtype.ext hz⟩
  rw [Ideal.one_eq_top, Ideal.map_top]
  trivial

#print axioms mem_map_of_dense
#print axioms invariants_mem_map_iff
end TorsionFields.Geometry.CMModel.Wild
