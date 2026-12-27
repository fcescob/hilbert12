import Research.Geometry.CompletedDomain
import Mathlib.RingTheory.RingHom.Unramified

/-! Finite-order approximation at a section. Formal unramifiedness is needed
only on the localized rings. The common section gives a splitting on residue
fields; neither finiteness of the map nor smoothness of the rings is needed. -/
namespace TorsionFields.Geometry.Disk
open IsLocalRing Rigidity.InverseSpectrum

section Local
variable {A B : Type*} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
  (f : A →+* B) (g : B →+* A)

/-- In a truncated closed fiber, the identity and the residue splitting
agree by uniqueness of a lift through a nilpotent ideal. -/
private theorem unramified_closedFiber (hu : f.FormallyUnramified)
    (hg : ∀ x, x - f (g x) ∈ maximalIdeal B) (n : ℕ) (x : B) :
    x - f (g x) ∈ (maximalIdeal A).map f ⊔ maximalIdeal B ^ n := by
  let := f.toAlgebra
  have : Algebra.FormallyUnramified A B := hu
  let J := (maximalIdeal A).map f ⊔ maximalIdeal B ^ n
  let q := Ideal.Quotient.mk J
  let I := (maximalIdeal B).map q
  have hi : IsNilpotent I := by
    refine ⟨n, ?_⟩
    dsimp only [I]
    rw [← Ideal.map_pow]
    exact le_bot_iff.mp ((Ideal.map_mono (show maximalIdeal B ^ n ≤ J from le_sup_right)).trans
      (Ideal.map_quotient_self J).le)
  let r : B →ₐ[A] B ⧸ J :=
    { toRingHom := q.comp (f.comp g)
      commutes' := by
        intro a
        change q (f (g (f a))) = q (f a)
        apply Eq.symm
        apply Ideal.Quotient.eq.mpr
        rw [← map_sub]
        refine Submodule.mem_sup_left (Ideal.mem_map_of_mem f ?_)
        rw [mem_maximalIdeal, mem_nonunits_iff]
        intro h
        have h' := h.map f
        rw [map_sub] at h'
        exact (mem_nonunits_iff.mp ((mem_maximalIdeal _).mp (hg (f a)))) h' }
  have he : Ideal.Quotient.mkₐ A J = r := by
    apply Algebra.FormallyUnramified.ext I hi
    intro b
    apply Ideal.Quotient.eq.mpr
    change q b - q (f (g b)) ∈ I
    rw [← map_sub]
    exact Ideal.mem_map_of_mem _ (hg b)
  exact Ideal.Quotient.eq.mp (show q x = q (f (g x)) from AlgHom.congr_fun he x)

/-- With a split residue identity, a formally unramified local homomorphism
is surjective on jets of every order. -/
theorem approximate_of_formallyUnramified [IsLocalHom f] (hu : f.FormallyUnramified)
    (hg : ∀ x, x - f (g x) ∈ maximalIdeal B) (n : ℕ) (x : B) :
    ∃ a : A, x - f a ∈ maximalIdeal B ^ n := by
  induction n generalizing x with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨y, hy, z, hz, he⟩ := Submodule.mem_sup.mp (unramified_closedFiber f g hu hg (n+1) x)
    have approx (b : B) : ∃ a : A, b * y - f a ∈ maximalIdeal B ^ (n + 1) := by
      clear he
      induction hy using Submodule.span_induction generalizing b with
      | mem y hy =>
        obtain ⟨t, ht, rfl⟩ := hy
        obtain ⟨a, ha⟩ := ih b
        refine ⟨a*t, ?_⟩
        rw [map_mul, ← sub_mul, pow_succ]
        exact Ideal.mul_mem_mul ha (map_maximalIdeal_le f (Ideal.mem_map_of_mem _ ht))
      | zero => exact ⟨0, by simp⟩
      | add u v _ _ ihu ihv =>
        obtain ⟨c, hc⟩ := ihu b
        obtain ⟨d, hd⟩ := ihv b
        exact ⟨c + d, by rw [mul_add, map_add, add_sub_add_comm]; exact Ideal.add_mem _ hc hd⟩
      | smul a u _ ihu => rw [smul_eq_mul, ← mul_assoc]; exact ihu (b*a)
    obtain ⟨a, ha⟩ := approx 1
    rw [one_mul] at ha
    refine ⟨g x + a, ?_⟩
    rw [map_add, sub_add_eq_sub_sub, ← he, add_sub_right_comm]
    exact Ideal.add_mem _ ha hz
end Local

variable {O R T : Type*} [CommRing O] [CommRing R] [CommRing T]
  {p : PrimeSpectrum R} {q : PrimeSpectrum T}

/-- Clear the denominator of a localized approximation. Only a denominator
from the source, outside the source section prime, is needed. -/
theorem approximate_genericJet_of_formallyUnramified
    (e : R →+* O) (h : T →+* R) (σ : O →+* T)
    (hp : p.asIdeal = RingHom.ker e) (hq : q.asIdeal = p.asIdeal.comap h)
    (hs : (e.comp h).comp σ = RingHom.id O)
    (hu : (Localization.localRingHom q.asIdeal p.asIdeal h hq).FormallyUnramified)
    (j : ℕ) (x : R) :
    ∃ s ∉ q.asIdeal, ∃ t : T, h s * x - h t ∈ genericJetIdeal p j := by
  let A := Localization.AtPrime q.asIdeal
  let B := Localization.AtPrime p.asIdeal
  let f := Localization.localRingHom q.asIdeal p.asIdeal h hq
  have hs' (c : O) : e (h (σ c)) = c := RingHom.congr_fun hs c
  have hp' : p.asIdeal = q.asIdeal.comap (σ.comp e) := by
    ext r
    rw [hq, Ideal.mem_comap, Ideal.mem_comap, hp, RingHom.mem_ker, RingHom.mem_ker,
      RingHom.comp_apply, hs']
  let g := Localization.localRingHom p.asIdeal q.asIdeal (σ.comp e) hp'
  have hr : residue B = (residue B).comp (f.comp g) := by
    apply IsLocalization.ringHom_ext p.asIdeal.primeCompl
    apply RingHom.ext
    intro r
    change residue B (algebraMap R B r) = residue B (f (g (algebraMap R B r)))
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, show g _ = _ from
      Localization.localRingHom_to_map _ _ _ hp' r, show f _ = _ from
      Localization.localRingHom_to_map _ _ _ hq _, ← map_sub,
      IsLocalization.AtPrime.to_map_mem_maximal_iff B p.asIdeal, hp, RingHom.mem_ker,
      map_sub, RingHom.comp_apply, hs', sub_self]
  have hg (b : B) : b - f (g b) ∈ maximalIdeal B := by
    rw [← residue_eq_zero_iff, map_sub, sub_eq_zero]
    exact RingHom.congr_fun hr b
  obtain ⟨a, ha⟩ := approximate_of_formallyUnramified f g hu hg j (algebraMap R B x)
  obtain ⟨⟨t, s⟩, ht⟩ := IsLocalization.surj q.asIdeal.primeCompl a
  have hst := congrArg f (show a * algebraMap T A s.val = algebraMap T A t from ht)
  rw [map_mul, show f _ = _ from Localization.localRingHom_to_map _ _ _ hq s.val,
    show f _ = _ from Localization.localRingHom_to_map _ _ _ hq t] at hst
  refine ⟨s, s.property, t, ?_⟩
  change algebraMap R B (h s * x - h t) ∈ maximalIdeal B ^ j
  rw [map_sub, map_mul, ← hst, mul_comm (f a), ← mul_sub]
  exact Ideal.mul_mem_left _ _ ha

#print axioms approximate_of_formallyUnramified
#print axioms approximate_genericJet_of_formallyUnramified
end TorsionFields.Geometry.Disk
