import Research.Geometry.StalkFiniteLoop
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.RingTheory.RingHom.Injective
import Mathlib.RingTheory.Unramified.LocalRing

namespace TorsionFields.Geometry.Disk

open AlgebraicGeometry CategoryTheory PrimeSpectrum

universe u

/-- With a single prime over `p`, localizing the finite algebra on the base
already gives its local ring at that prime. -/
private lemma localized_singleton {A B : Type*} [CommRing A] [CommRing B]
    (g : A →+* B) (hg : g.Finite) (p : PrimeSpectrum A) (q : PrimeSpectrum B)
    (e : comap g q = p) (hs : ∀ Q, comap g Q = p → Q = q) :
    let σ := Localization.localRingHom p.asIdeal q.asIdeal g (congrArg asIdeal e.symm)
    σ.Finite ∧ (Function.Injective g → Function.Injective σ) := by
  let := g.toAlgebra
  have : Module.Finite A B := hg
  have hover : q.asIdeal.LiesOver p.asIdeal := ⟨congrArg asIdeal e.symm⟩
  have hsingle : p.asIdeal.primesOver B = {q.asIdeal} := by
    ext J
    constructor
    · rintro ⟨hJ, hJp⟩
      exact congrArg asIdeal (hs ⟨J, hJ⟩ (PrimeSpectrum.ext hJp.1.symm))
    · rintro rfl
      exact ⟨q.isPrime, hover⟩
  let := Localization.AtPrime.algebraOfLiesOver p.asIdeal q.asIdeal
  refine ⟨Localization.finite_of_primesOver_eq_singleton hsingle, fun hinj ↦ ?_⟩
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr hinj
  exact Localization.localRingHom_injective_of_primesOver_eq_singleton hsingle

variable {X Y : Scheme.{u}}

private lemma stalkMap_singleton (f : X ⟶ Y) [IsFinite f] (x : X)
    (hs : f ⁻¹' {f x} = {x}) :
    (f.stalkMap x).hom.Finite ∧
      (IsSchemeTheoreticallyDominant f → Function.Injective (f.stalkMap x).hom) := by
  obtain ⟨U, hU, hx, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens
    (show f x ∈ (⊤ : Y.Opens) from trivial)
  let V := f ⁻¹ᵁ U
  have hV : IsAffineOpen V := hU.preimage f
  have hxV : x ∈ V := hx
  let i := IsAffineOpen.arrowStalkMapIso f U hU V hV le_rfl hxV
  have hsingle : ∀ Q, comap (f.appLE U V le_rfl).hom Q = hU.primeIdealOf ⟨f x, hx⟩ →
      Q = hV.primeIdealOf ⟨x, hxV⟩ := by
    intro Q
    have hsurj : Function.Surjective hV.primeIdealOf := hV.isoSpec.hom.homeomorph.surjective
    obtain ⟨⟨z, hz⟩, rfl⟩ := hsurj Q
    rw [IsAffineOpen.comap_primeIdealOf_appLE U hU V hV le_rfl hz]
    intro heq
    have he : f z = f x := congrArg Subtype.val
      (show (⟨f z, hz⟩ : U) = ⟨f x, hx⟩ from hU.isoSpec.hom.homeomorph.injective heq)
    exact congrArg hV.primeIdealOf (Subtype.ext (show z ∈ ({x} : Set X) by
      rw [← hs]; exact he))
  have hfin : (f.appLE U V le_rfl).hom.Finite := by
    rw [Scheme.Hom.appLE_eq_app]
    exact f.finite_app U hU
  obtain ⟨hf, hi⟩ := localized_singleton _ hfin _ _
    (IsAffineOpen.comap_primeIdealOf_appLE U hU V hV le_rfl hxV) hsingle
  refine ⟨(RingHom.finite_respectsIso.arrow_mk_iso_iff i).mpr hf, fun h ↦
    (RingHom.injective_respectsIso.arrow_mk_iso_iff i).mpr (hi ?_)⟩
  rw [Scheme.Hom.appLE_eq_app]
  exact f.app_injective U

/-- A finite morphism is finite on local rings at a singleton fiber. -/
lemma stalkMap_finite (f : X ⟶ Y) [IsFinite f] (x : X) (hs : f ⁻¹' {f x} = {x}) :
    (f.stalkMap x).hom.Finite :=
  (stalkMap_singleton f x hs).1

/-- Dominance over a reduced target gives injectivity on the same local rings. -/
lemma stalkMap_injective (f : X ⟶ Y) [IsFinite f] [IsDominant f] [IsReduced Y]
    (x : X) (hs : f ⁻¹' {f x} = {x}) : Function.Injective (f.stalkMap x).hom :=
  (stalkMap_singleton f x hs).2 (.of_isDominant f)

lemma loop_finite (F : X ⟶ X) [IsFinite F] (y : X) (h : F y = y)
    (hs : F ⁻¹' {y} = {y}) : (loop F y h).Finite := by
  unfold loop
  rw [CommRingCat.hom_comp, RingHom.finite_respectsIso.cancel_left_isIso]
  exact stalkMap_finite F y (by rw [h, hs])

lemma loop_injective (F : X ⟶ X) [IsFinite F] [IsDominant F] [IsReduced X]
    (y : X) (h : F y = y) (hs : F ⁻¹' {y} = {y}) : Function.Injective (loop F y h) := by
  unfold loop
  rw [CommRingCat.hom_comp, RingHom.injective_respectsIso.cancel_left_isIso]
  exact stalkMap_injective F y (by rw [h, hs])

end TorsionFields.Geometry.Disk
