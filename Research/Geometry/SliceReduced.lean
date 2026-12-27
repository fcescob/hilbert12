import Research.Geometry.ReducedBaseEnd

/-! Reducedness and the arithmetic generic point of a flat slice over the integers
of a number field. No action on the slice is required. -/
namespace TorsionFields.Geometry

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField TopologicalSpace
open ReturnComparison

variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}} (π : X ⟶ Base K)

private lemma flat_genericMap_self (K : Type) [Field K] [NumberField K] : Flat (genericMap K K) :=
  Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr (inferInstanceAs (Module.Flat (𝓞 K) K)))

/-- The arithmetic generic projection is a flat preimmersion. Its local rings
are unchanged, even if the original scheme is not flat. -/
lemma genericPullback_fst_stalkMap_iso (x : ↥(pullback π (genericMap K K))) :
    IsIso ((pullback.fst π (genericMap K K)).stalkMap x) := by
  have := genericMap_isPreimmersion K
  have := flat_genericMap_self K
  let p := pullback.fst π (genericMap K K)
  let := (p.stalkMap x).hom.toAlgebra
  have : Module.Flat (X.presheaf.stalk (p x)) ((pullback π (genericMap K K)).presheaf.stalk x) :=
    Flat.stalkMap p x
  have : IsLocalHom (algebraMap (X.presheaf.stalk (p x))
      ((pullback π (genericMap K K)).presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom (p.stalkMap x).hom)
  have hf : (p.stalkMap x).hom.FaithfullyFlat := Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact (ConcreteCategory.isIso_iff_bijective _).mpr ⟨hf.injective, p.stalkMap_surjective x⟩

lemma genericPullback_reduced [IsReduced X] : IsReduced (pullback π (genericMap K K)) := by
  refine @isReduced_of_isReduced_stalk (pullback π (genericMap K K)) ?_
  intro x
  have := genericPullback_fst_stalkMap_iso π x
  let i := inv ((pullback.fst π (genericMap K K)).stalkMap x)
  exact isReduced_of_injective i.hom (ConcreteCategory.bijective_of_isIso i).1

/-- Characteristic zero preserves reducedness under the further field extension. -/
lemma genericPullback_reduced_extension [IsReduced X] [IsProper π] (F : Type) [Field F]
    [Algebra K F] : IsReduced (pullback π (genericMap K F)) := by
  let t := pullback.snd π (genericMap K K)
  have := genericPullback_reduced π
  have : IsLocallyNoetherian (pullback π (genericMap K K)) := LocallyOfFiniteType.isLocallyNoetherian t
  have : CompactSpace ↥(pullback π (genericMap K K)) := QuasiCompact.compactSpace_of_compactSpace t
  have : AlgebraicGeometry.IsNoetherian (pullback π (genericMap K K)) := {}
  have : NoetherianSpace ↥(pullback π (genericMap K K)) := AlgebraicGeometry.IsNoetherian.noetherianSpace
  have := Model.reduced_field_extension t (algebraMap K F)
  have he : sp (algebraMap K F) ≫ genericMap K K = genericMap K F := by
    unfold genericMap sp
    rw [← Spec.map_comp]
    rfl
  let e := pullbackLeftPullbackSndIso π (genericMap K K) (sp (algebraMap K F)) ≪≫
    pullback.congrHom (rfl : π = π) he
  exact isReduced_of_isOpenImmersion e.inv

private lemma fraction_schematic (O F : Type) [CommRing O] [IsDomain O] [Field F]
    [Algebra O F] [IsFractionRing O F] : IsSchemeTheoreticallyDominant (sp (algebraMap O F)) := by
  have : IsDominant (sp (algebraMap O F)) := by
    refine ⟨fun x => ?_⟩
    have he : sp (algebraMap O F) (⊥ : PrimeSpectrum F) = (⊥ : PrimeSpectrum O) :=
      PrimeSpectrum.ext ((RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective O F))
    exact ((PrimeSpectrum.le_iff_specializes _ x).mp bot_le).mem_closed isClosed_closure
      (subset_closure ⟨_, he⟩)
  exact .of_isDominant _

/-- Over a domain whose fraction field lies over `K`, flatness makes the reduced
generic fibre schematically dense. The special fibres need not be reduced. -/
theorem pullback_reduced_of_genericMap [IsReduced X] [IsProper π] [Flat π]
    {O : Type} [CommRing O] [IsDomain O] (g : Spec (.of O) ⟶ Base K) (F : Type)
    [Field F] [Algebra O F] [IsFractionRing O F] [Algebra K F]
    (hg : sp (algebraMap O F) ≫ g = genericMap K F) : IsReduced (pullback π g) := by
  have := fraction_schematic O F
  have := genericPullback_reduced_extension π F
  let e := pullbackLeftPullbackSndIso π g (sp (algebraMap O F)) ≪≫
    pullback.congrHom (rfl : π = π) hg
  have := isReduced_of_isOpenImmersion e.hom
  exact IsSchemeTheoreticallyDominant.isReduced
    (pullback.fst (pullback.snd π g) (sp (algebraMap O F)))

lemma genericPullback_fst_dominant [Flat π] : IsDominant (pullback.fst π (genericMap K K)) := by
  have : IsSchemeTheoreticallyDominant (genericMap K K) := fraction_schematic (𝓞 K) K
  infer_instance

/-- Flatness lifts the generic point of `X` to the generic fibre. Since the
projection embeds the underlying space, the lift specializes to the entire fibre. -/
theorem isIntegral_genericPullback [IsIntegral X] [Flat π] :
    IsIntegral (pullback π (genericMap K K)) := by
  let p := pullback.fst π (genericMap K K)
  have := genericMap_isPreimmersion K
  have := flat_genericMap_self K
  have := genericPullback_fst_dominant π
  obtain ⟨x⟩ := p.denseRange.nonempty
  obtain ⟨η, _, hη⟩ := Flat.generalizingMap p (genericPoint_specializes (p x))
  have h : IsGenericPoint η Set.univ := by
    refine isGenericPoint_iff_specializes.mpr fun y => iff_of_true ?_ trivial
    rw [← p.isEmbedding.isInducing.specializes_iff, hη]
    exact genericPoint_specializes _
  have : IrreducibleSpace ↥(pullback π (genericMap K K)) := (irreducibleSpace_def _).mpr h.isIrreducible
  have := genericPullback_reduced π
  exact isIntegral_of_irreducibleSpace_of_isReduced _

attribute [local instance] isIntegral_genericPullback in
theorem genericPullback_fst_genericPoint [IsIntegral X] [Flat π] :
    pullback.fst π (genericMap K K) (genericPoint ↥(pullback π (genericMap K K))) =
      genericPoint X := by
  have := genericPullback_fst_dominant π
  exact CoprimeLifting.map_generic _

#print axioms genericPullback_fst_stalkMap_iso
#print axioms genericPullback_reduced
#print axioms genericPullback_reduced_extension
#print axioms pullback_reduced_of_genericMap
#print axioms genericPullback_fst_dominant
#print axioms isIntegral_genericPullback
#print axioms genericPullback_fst_genericPoint

end TorsionFields.Geometry
