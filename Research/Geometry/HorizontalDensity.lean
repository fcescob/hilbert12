import Research.InverseDensity
import Research.Geometry.ExceptionalOrbit
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.Spectrum.Prime.Chevalley

/-! Density and nonvanishing on the entire inverse tree below a horizontal inverse point. -/
namespace TorsionFields.Rigidity.InverseSpectrum
open PrimeSpectrum IsLocalRing

variable {R : Type*} [CommRing R] {f : R →+* R} {π h : R} {Q : ℕ}
  {z t x : PrimeSpectrum R}

private lemma finite_iterate (hf : f.Finite) (n : ℕ) : (f ^ n).Finite := by
  induction n with
  | zero => rw [pow_zero]; exact RingHom.Finite.id R
  | succ n ih => rw [pow_succ, RingHom.mul_def]; exact ih.comp hf

private lemma open_comap {A B : Type*} [CommRing A] [CommRing B] [IsNoetherianRing A]
    [IsIntegrallyClosed A] [IsDomain B] {g : A →+* B} (hg : g.Finite)
    (hi : Function.Injective g) : IsOpenMap (comap g) := by
  let := g.toAlgebra
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr hi
  have : Module.Finite A B := hg
  have : Algebra.FinitePresentation A B := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact isOpenMap_comap_of_hasGoingDown_of_finitePresentation (R := A) (S := B)

/-- The inverse tree of any preimage of the fixed section is dense. Openness gives
backward stability of the closure; Noetherianity and surjectivity then give forward
stability, bringing the section into the closure. -/
theorem frobenius_descendant_density_of_isOpenMap [IsNoetherianRing R] [IsLocalRing R]
    [Finite (ResidueField R)] [IsDomain R]
    (hf : f.Finite) (hinj : Function.Injective f) (ho : IsOpenMap (comap f))
    (hπ : π ∈ maximalIdeal R)
    (hfix : f π = π) (hQ : 1 < Q) (hF : ∀ r, f r - r ^ Q ∈ Ideal.span {π})
    (hz : π ∉ z.asIdeal) (hsection : comap f z = z) (he : EtaleAt f z)
    (ht : t ∈ inverseOrbit f z) : vanishingIdeal (inverseOrbit f t) = ⊥ := by
  let S := closure (inverseOrbit f t)
  have hinv : comap f ⁻¹' S = S := by
    apply Geometry.ExceptionalOrbit.preimage_eq_of_subset (continuous_comap f)
      (hf.to_isIntegral.comap_surjective hinj) isClosed_closure
    refine ho.preimage_closure_subset_closure_preimage.trans (closure_mono ?_)
    rintro y ⟨n, hn⟩
    exact ⟨n + 1, hn⟩
  have hzS : z ∈ S := by
    obtain ⟨n, hn⟩ := ht
    rw [← hn]
    exact (Function.IsFixedPt.preimage_iterate hinv n).ge (subset_closure ⟨0, rfl⟩)
  have hS (y : PrimeSpectrum R) : comap f y ∈ S ↔ y ∈ S := Set.ext_iff.mp hinv y
  rw [← vanishingIdeal_closure, ← Ideal.map_eq_bot_iff_of_injective
    (IsLocalization.injective (Localization.AtPrime z.asIdeal) z.asIdeal.primeCompl_le_nonZeroDivisors)]
  refine map_vanishingIdeal_eq_bot hf hinj hS (subset_closure hzS) hsection he hQ fun n hn ↦ ?_
  exact horizontalDegree (finite_iterate hf n) (hinj.iterate n) hπ
    ((show Function.IsFixedPt f π from hfix).iterate n) (one_lt_pow₀ hQ hn.ne')
    (verticalIterate hF n) hz

/-- Over a normal domain, going down supplies the requisite openness. -/
theorem frobenius_descendant_density [IsNoetherianRing R] [IsLocalRing R]
    [Finite (ResidueField R)] [IsDomain R] [IsIntegrallyClosed R]
    (hf : f.Finite) (hinj : Function.Injective f) (hπ : π ∈ maximalIdeal R)
    (hfix : f π = π) (hQ : 1 < Q) (hF : ∀ r, f r - r ^ Q ∈ Ideal.span {π})
    (hz : π ∉ z.asIdeal) (hsection : comap f z = z) (he : EtaleAt f z)
    (ht : t ∈ inverseOrbit f z) : vanishingIdeal (inverseOrbit f t) = ⊥ :=
  frobenius_descendant_density_of_isOpenMap hf hinj (open_comap hf hinj)
    hπ hfix hQ hF hz hsection he ht

#print axioms frobenius_descendant_density_of_isOpenMap

variable {O : Type*} [CommRing O] [IsDomain O] [IsIntegrallyClosed O] {a : R →+* O}

open Polynomial in
/-- Transfer divisibility from an integral image to a normal domain. Scaling the
monic equation clears the denominator before passing through the common quotient. -/
private lemma dvd_of_integral_image {B : Type*} [CommRing B] {g : R →+* B}
    (hg : g.IsIntegral) (hk : RingHom.ker g ≤ RingHom.ker a) (hπ : a π ≠ 0)
    (hd : g π ∣ g h) : a π ∣ a h := by
  obtain ⟨b, hb⟩ := hd
  obtain ⟨p, hp, he⟩ := hg b
  have ha : a ((p.scaleRoots π).eval h) = 0 := by
    apply RingHom.mem_ker.mp
    apply hk
    rw [RingHom.mem_ker, ← eval₂_at_apply, hb]
    exact scaleRoots_eval₂_eq_zero g he
  let i := algebraMap O (FractionRing O)
  let k := i.comp a
  have hi : Function.Injective i := IsFractionRing.injective O _
  have hne : k π ≠ 0 := (map_ne_zero_iff i hi).mpr hπ
  have hint : IsIntegral O (k h / k π) := by
    refine ⟨p.map a, hp.map a, ?_⟩
    rw [eval₂_map]
    have heq : k ((p.scaleRoots π).eval h) = 0 := by rw [show k = i.comp a from rfl,
      RingHom.comp_apply, ha, map_zero]
    rw [← eval₂_at_apply, ← mul_div_cancel₀ (k h) hne, scaleRoots_eval₂_mul] at heq
    exact (mul_eq_zero.mp heq).resolve_left (pow_ne_zero _ hne)
  obtain ⟨c, hc⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  refine ⟨c, hi ?_⟩
  rw [map_mul, show i c = _ from hc]
  exact (mul_div_cancel₀ (k h) hne).symm

/-- A value not divisible by the uniformizer at `t` cannot vanish at any descendant.
The quotient at the descendant is integral over the image of the iterated map. -/
theorem notMem_of_not_dvd_of_mem_inverseOrbit (hf : f.Finite) (hfix : f π = π)
    (hQ : 1 < Q) (hF : ∀ r, f r - r ^ Q ∈ Ideal.span {π})
    (ha : RingHom.ker a = t.asIdeal) (hπ : a π ≠ 0) (hh : ¬ a π ∣ a h)
    (hx : x ∈ inverseOrbit f t) : h ∉ x.asIdeal := by
  intro hvan
  obtain ⟨n, hn⟩ := hx
  rw [← comap_pow] at hn
  let q := Ideal.Quotient.mk x.asIdeal
  have hq : q.Finite := RingHom.Finite.of_surjective q Ideal.Quotient.mk_surjective
  apply hh
  apply dvd_of_integral_image (hq.comp (finite_iterate hf n)).to_isIntegral _ hπ
  · have hπn : (f ^ n) π = π := (show Function.IsFixedPt f π from hfix).iterate n
    have hv : q h = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hvan
    have hd := map_dvd q (Ideal.mem_span_singleton.mp (verticalIterate hF n h))
    rw [map_sub, map_pow, hv, zero_pow (pow_pos (Nat.zero_lt_of_lt hQ) n).ne', sub_zero] at hd
    rwa [RingHom.comp_apply, RingHom.comp_apply, hπn]
  · rw [← RingHom.comap_ker, ha, ← hn]
    exact le_of_eq (congrArg (Ideal.comap (f ^ n)) Ideal.mk_ker)

#print axioms frobenius_descendant_density
#print axioms notMem_of_not_dvd_of_mem_inverseOrbit
end TorsionFields.Rigidity.InverseSpectrum
