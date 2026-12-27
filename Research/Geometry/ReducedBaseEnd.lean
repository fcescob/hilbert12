import Research.Geometry.UniformModelOpenBase
import Research.Geometry.SplitChart
import Lib.General.Algebra.RegularLocal.RegularSmooth
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-! Reducedness of the entire model after a local base change. The dense
smooth locus of the generic fibre stays schematically dense over any field
extension. Flatness then detects nilpotents on the generic fibre. -/
noncomputable section
namespace TorsionFields.Geometry.Model
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace IsLocalRing NumberField
open ReturnComparison

section Fields
variable {k F : Type} [Field k] [Field F]

private theorem smoothSpec_reduced {A : CommRingCat.{0}} (f : Spec A ⟶ Spec (.of F)) [Smooth f] :
    IsReduced (Spec A) := by
  obtain ⟨i, rfl⟩ := Spec.map_surjective f
  let : Algebra F A := i.hom.toAlgebra
  have : Algebra.Smooth F A := (HasRingHomProperty.Spec_iff (P := @Smooth)).mp ‹Smooth (Spec.map i)›
  have : _root_.IsReduced A := by
    apply isReduced_ofLocalizationMaximal
    intro J hJ
    have := New.RegularLocal.isDomain_localization_of_smooth F A J
    infer_instance
  infer_instance

private theorem smooth_reduced {X : Scheme.{0}} (f : X ⟶ Spec (.of F)) [Smooth f] :
    IsReduced X := by
  have (i : X.affineCover.I₀) : IsReduced (X.affineCover.X i) :=
    @smoothSpec_reduced F _ _ (X.affineCover.f i ≫ f)
      (inferInstanceAs (Smooth (X.affineCover.f i ≫ f)))
  exact IsReduced.of_openCover X X.affineCover

/-- A reduced finite-type scheme over a perfect field stays reduced after
arbitrary extension of the field, including transcendental extensions. -/
theorem reduced_field_extension {X : Scheme.{0}} [IsReduced X] [PerfectField k] [NoetherianSpace X]
    (π : X ⟶ Spec (.of k)) [LocallyOfFinitePresentation π] (i : k →+* F) :
    IsReduced (pullback π (sp i)) := by
  let U := π.smoothLocus
  have : IsDominant U.ι := by
    rw [isDominant_iff, DenseRange, Scheme.Opens.range_ι]
    exact π.dense_smoothLocus_of_perfectField
  have : IsSchemeTheoreticallyDominant U.ι := .of_isDominant _
  have : NoetherianSpace U.toScheme := inferInstanceAs (NoetherianSpace (U : Set X))
  have : Smooth (U.ι ≫ π) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
    exact top_unique fun x _ ↦ x.property
  let : Algebra k F := i.toAlgebra
  have : Flat (sp i) := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr
    (inferInstanceAs (Module.Flat k F)))
  have := smooth_reduced (pullback.snd (U.ι ≫ π) (sp i))
  have := isReduced_of_isOpenImmersion (pullbackRightPullbackFstIso π (sp i) U.ι).hom
  exact IsSchemeTheoreticallyDominant.isReduced (pullback.snd U.ι (pullback.fst π (sp i)))

private theorem fraction_schematic (O F : Type) [CommRing O] [IsDomain O] [Field F]
    [Algebra O F] [IsFractionRing O F] : IsSchemeTheoreticallyDominant (sp (algebraMap O F)) := by
  have : IsDominant (sp (algebraMap O F)) := by
    refine ⟨fun x ↦ ?_⟩
    have he : sp (algebraMap O F) (⊥ : PrimeSpectrum F) = (⊥ : PrimeSpectrum O) :=
      PrimeSpectrum.ext ((RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective O F))
    exact ((PrimeSpectrum.le_iff_specializes _ x).mp bot_le).mem_closed isClosed_closure
      (subset_closure ⟨_, he⟩)
  exact .of_isDominant _

end Fields

variable {K : Type} [Field K] [NumberField K] (Y : Model K)

/-- Generic surjectivity implies surjectivity on the proper model itself. -/
theorem surjective_of_geometricEnd [IsProper Y.π] {a : Id K}
    (ha : Function.Surjective (Y.geometricEnd K a)) : Surjective (Y.ψ a) := by
  have : IsSchemeTheoreticallyDominant (genericMap K K) := fraction_schematic (𝓞 K) K
  have : Surjective (Y.geometricEnd K a) := ⟨ha⟩
  have : IsDominant (pullback.fst Y.π (genericMap K K) ≫ Y.ψ a) := by
    rw [← Y.baseEnd_fst]
    infer_instance
  have := IsDominant.of_comp (pullback.fst Y.π (genericMap K K)) (Y.ψ a)
  have : IsProper (Y.ψ a ≫ Y.π) := by rw [Y.over]; infer_instance
  have : IsProper (Y.ψ a) := .of_comp _ Y.π
  exact surjective_of_isDominant_of_isClosed_range _ (Y.ψ a).isClosedMap.isClosed_range

/-- Consequently the base-changed operator is surjective over every base. -/
theorem baseEnd_surjective_of_geometricEnd [IsProper Y.π] {S : Scheme.{0}} (g : S ⟶ Base K)
    {a : Id K} (ha : Function.Surjective (Y.geometricEnd K a)) : Surjective (Y.baseEnd g a) := by
  have := Y.surjective_of_geometricEnd ha
  exact MorphismProperty.of_isPullback (P := @Surjective) (Y.isPullback_baseEnd g a) this

section Reduced
variable [IsReduced Y.X]

/-- The arithmetic generic fibre remains reduced over any extension of `K`. -/
theorem geometricFiber_reduced (F : Type) [Field F] [Algebra K F] :
    IsReduced (Y.geometricFiber F) := by
  have := Y.geometricFiber_self_reduced
  have := Y.geometricFiber_noetherian K
  have := reduced_field_extension (pullback.snd Y.π (genericMap K K)) (algebraMap K F)
  have he : sp (algebraMap K F) ≫ genericMap K K = genericMap K F := by
    unfold genericMap sp
    rw [← Spec.map_comp]
    rfl
  let e := pullbackLeftPullbackSndIso Y.π (genericMap K K) (sp (algebraMap K F)) ≪≫
    pullback.congrHom (rfl : Y.π = Y.π) he
  exact isReduced_of_isOpenImmersion e.inv

variable {O : Type} [CommRing O] [IsDomain O] (g : Spec (.of O) ⟶ Base K)

/-- In particular, completion at a place preserves reducedness. Neither
properness nor any condition on the special fibre is required. -/
theorem pullback_reduced_of_genericMap (F : Type) [Field F] [Algebra O F] [IsFractionRing O F]
    [Algebra K F] (hb : sp (algebraMap O F) ≫ g = genericMap K F) :
    IsReduced (pullback Y.π g) := by
  have := fraction_schematic O F
  have := Y.geometricFiber_reduced F
  let e := pullbackLeftPullbackSndIso Y.π g (sp (algebraMap O F)) ≪≫
    pullback.congrHom (rfl : Y.π = Y.π) hb
  have := isReduced_of_isOpenImmersion e.hom
  exact IsSchemeTheoreticallyDominant.isReduced
    (pullback.fst (pullback.snd Y.π g) (sp (algebraMap O F)))

/-- The embedding may vary with the place, so it need not be an instance. -/
theorem pullback_reduced_of_embedding {F : Type} [Field F] [Algebra O F] [IsFractionRing O F]
    (i : K →+* F) (hb : sp (algebraMap O F) ≫ g = sp i ≫ genericMap K K) :
    IsReduced (pullback Y.π g) := by
  let : Algebra K F := i.toAlgebra
  apply Y.pullback_reduced_of_genericMap g F
  rw [hb, genericMap, genericMap, ← Spec.map_comp]
  rfl

end Reduced

namespace SplitChart
variable {Y} {D : Type} [Field D] [Algebra K D] {P : Y.Pt D}
  {p : ℕ} [Fact p.Prime] {ι : D →+* ℚ_[p]} {v : Place K} {J : Type} [Fintype J]
  (C : Y.SplitChart P ι v J)

/-- Compatibility of the section on the generic fibre determines the
embedding on the base, even though the chart only records `ι`. -/
lemma genericBase_eq : sp (algebraMap ℤ_[p] ℚ_[p]) ≫ C.g =
    sp (ι.comp (algebraMap K D)) ≫ genericMap K K := by
  have h : sp (algebraMap ℤ_[p] ℚ_[p]) ≫ C.g = sp ι ≫ genericMap K D := by
    rw [← P.property, ← Category.assoc (sp ι), ← C.generic_eq, Category.assoc, Category.assoc,
      pullback.condition, ← Category.assoc C.z, C.section_eq, Category.id_comp]
  rw [h, genericMap, genericMap, ← Spec.map_comp, ← Spec.map_comp]
  rfl

instance pullback_reduced [IsReduced Y.X] : IsReduced (pullback Y.π C.g) :=
  Y.pullback_reduced_of_embedding C.g _ C.genericBase_eq

lemma baseEnd_surjective [IsProper Y.π] {a : Id K}
    (ha : Function.Surjective (Y.geometricEnd K a)) : Surjective (Y.baseEnd C.g a) :=
  Y.baseEnd_surjective_of_geometricEnd C.g ha

end SplitChart

#print axioms geometricFiber_reduced
#print axioms pullback_reduced_of_genericMap
#print axioms pullback_reduced_of_embedding
#print axioms baseEnd_surjective_of_geometricEnd
#print axioms SplitChart.pullback_reduced
#print axioms SplitChart.baseEnd_surjective
end TorsionFields.Geometry.Model
