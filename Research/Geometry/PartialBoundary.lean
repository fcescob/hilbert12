import Research.Geometry.StableClosureBase
import Mathlib.AlgebraicGeometry.Noetherian

/-! The part of a closed set that traps a submonoid orbit, and its flat
reduced horizontal closure. No properness of the ambient model is needed. -/
noncomputable section
namespace TorsionFields.Geometry.Model
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Filter
open Scheme.IdealSheafData

variable {K : Type} [Field K] [NumberField K] (Y : Model K)

/-- The generic point of each irreducible piece either lies over zero or maps
onto one closed point, which then accounts for the whole piece. -/
private lemma eventually_mem_horizontal {W : Set Y.X} (hW : IsClosed W) :
    ∀ᶠ v : Place K in cofinite, ∀ x ∈ W, Y.π x = ⟨v.asIdeal, inferInstance⟩ →
      x ∈ closure (W ∩ Y.π ⁻¹' {(⊥ : PrimeSpectrum (𝓞 K))}) := by
  have : IsLocallyNoetherian Y.X := LocallyOfFiniteType.isLocallyNoetherian Y.π
  have : CompactSpace Y.X := QuasiCompact.compactSpace_of_compactSpace Y.π
  have : AlgebraicGeometry.IsNoetherian Y.X := {}
  have : NoetherianSpace Y.X := AlgebraicGeometry.IsNoetherian.noetherianSpace
  obtain ⟨C, hfin, hc, hi, hcover⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hW
  have h (c) (hcr : c ∈ C) : ∀ᶠ v : Place K in cofinite,
      ∀ x ∈ c, Y.π x = ⟨v.asIdeal, inferInstance⟩ →
        x ∈ closure (W ∩ Y.π ⁻¹' {(⊥ : PrimeSpectrum (𝓞 K))}) := by
    let η := (hi c hcr).genericPoint
    have hg : IsGenericPoint η c := (hi c hcr).isGenericPoint_genericPoint (hc c hcr)
    by_cases hη : Y.π η = (⊥ : PrimeSpectrum (𝓞 K))
    · have hmem : η ∈ W := hcover.ge ⟨c, hcr, hg.mem⟩
      exact Eventually.of_forall fun _ _ hx _ ↦
        (hg.specializes hx).mem_closed isClosed_closure (subset_closure ⟨hmem, hη⟩)
    · let w : Place K := ⟨(Y.π η).asIdeal, (Y.π η).isPrime, fun he ↦ hη (PrimeSpectrum.ext he)⟩
      filter_upwards [eventually_cofinite_ne w] with v hv x hx he
      have hs := (hg.specializes hx).map Y.π.continuous
      rw [he] at hs
      exact False.elim (hv (IsDedekindDomain.HeightOneSpectrum.ext
        (w.isMaximal.eq_of_le v.isPrime.ne_top ((PrimeSpectrum.le_iff_specializes _ _).mpr hs)).symm))
  filter_upwards [(eventually_all_finite hfin).mpr h] with v hv x hx
  obtain ⟨c, hcr, hxc⟩ := Set.mem_sUnion.mp (hcover.le hx)
  exact hv c hcr x hxc

variable (S : Submonoid (Id K)) (D : Set Y.X)

/-- Points whose entire `S`-orbit stays in `D`. -/
def partialBoundary : Set Y.X := ⋂ a : S, Y.ψ a.val ⁻¹' D

/-- The closure of the generic fiber of the trapped set. -/
def horizontalBoundary : Set Y.X :=
  closure (Y.partialBoundary S D ∩ Y.π ⁻¹' {(⊥ : PrimeSpectrum (𝓞 K))})

/-- Outside finitely many places the trapped set agrees fiberwise with a flat
reduced closed subscheme on which all the operators in `S` restrict. -/
theorem exists_partialBoundary (hD : IsClosed D) :
    let W := Y.partialBoundary S D
    let Z := Y.horizontalBoundary S D
    IsClosed W ∧ W ⊆ D ∧ (∀ a ∈ S, Set.MapsTo (Y.ψ a) W W) ∧ Z ⊆ W ∧
      (∀ᶠ v : Place K in cofinite, ∀ x : Y.X, Y.π x = ⟨v.asIdeal, inferInstance⟩ →
        (x ∈ Z ↔ x ∈ W)) ∧
      ∃ (X : Scheme.{0}) (i : X ⟶ Y.X), AlgebraicGeometry.IsReduced X ∧
        IsClosedImmersion i ∧ Flat (i ≫ Y.π) ∧ Set.range i = Z ∧
        ∀ a ∈ S, ∃ g : X ⟶ X, g ≫ i = i ≫ Y.ψ a := by
  intro W Z
  have hW : IsClosed W := isClosed_iInter fun a : S ↦ hD.preimage (Y.ψ a.val).continuous
  have hWD : W ⊆ D := by
    intro x hx
    have h : Y.ψ 1 x ∈ D := Set.mem_iInter.mp hx (1 : S)
    rw [Y.one] at h
    exact h
  have hs : ∀ a ∈ S, Set.MapsTo (Y.ψ a) W W := by
    intro a ha x hx
    refine Set.mem_iInter.mpr fun b ↦ ?_
    change Y.ψ b.val (Y.ψ a x) ∈ D
    rw [← Scheme.Hom.comp_apply, ← Y.mul]
    exact Set.mem_iInter.mp hx (⟨a * b.val, S.mul_mem ha b.property⟩ : S)
  let T := W ∩ Y.π ⁻¹' {(⊥ : PrimeSpectrum (𝓞 K))}
  have hsub : Z ⊆ W := closure_minimal Set.inter_subset_left hW
  refine ⟨hW, hWD, hs, hsub, ?_, ?_⟩
  · filter_upwards [Y.eventually_mem_horizontal hW] with v hv x hx
    exact ⟨fun h ↦ hsub h, fun h ↦ hv x h hx⟩
  · let i := (vanishingIdeal (Closeds.closure T)).subschemeι
    have hred := StableClosure.reduced_vanishingIdeal (Closeds.closure T)
    have hr : Set.range i = Z :=
      (range_subschemeι _).trans (coe_support_vanishingIdeal (Closeds.closure T))
    refine ⟨_, i, hred, inferInstance, StableClosure.flat_closure Y.π T Set.inter_subset_right,
      hr, ?_⟩
    intro a ha
    have ht : Set.MapsTo (Y.ψ a) T T := by
      intro x hx
      refine ⟨hs a ha hx.1, ?_⟩
      change Y.π (Y.ψ a x) = (⊥ : PrimeSpectrum (𝓞 K))
      rw [← Scheme.Hom.comp_apply, Y.over]
      exact hx.2
    apply StableClosure.exists_lift i (i ≫ Y.ψ a)
    rintro _ ⟨x, rfl⟩
    exact hr.ge (ht.closure (Y.ψ a).continuous (hr.le (Set.mem_range_self x)))

#print axioms partialBoundary
#print axioms horizontalBoundary
#print axioms exists_partialBoundary
end TorsionFields.Geometry.Model
