import Research.Geometry.ChartUnramified
import Research.Geometry.StableClosure
import Research.Geometry.BranchCofinite
import Research.Geometry.ChartTangentPoint
import Research.Geometry.ChartTransport
import Research.Geometry.FormalUnramifiedSlope
import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-! From the étale locus on the generic fiber to the ordinary slope on a split disk. -/
noncomputable section
namespace TorsionFields.Geometry.Model
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing NumberField
open ReturnComparison Disk Rigidity.Chart
open scoped nonZeroDivisors

section Stalks
variable {X Y Z W : Scheme.{0}}

/-- A flat preimmersion, including the inclusion of the generic fiber, leaves
all local rings unchanged. -/
private theorem unramified_comp_iff (i : X ⟶ Y) [Flat i] [SurjectiveOnStalks i]
    (f : Y ⟶ Z) (x : X) :
    ((i ≫ f).stalkMap x).hom.FormallyUnramified ↔ (f.stalkMap (i x)).hom.FormallyUnramified := by
  have : IsIso (i.stalkMap x) := by
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    refine ⟨?_, i.stalkMap_surjective x⟩
    refine RingHom.FaithfullyFlat.injective (f := (i.stalkMap x).hom) ?_
    let := (i.stalkMap x).hom.toAlgebra
    have : Module.Flat (Y.presheaf.stalk (i x)) (X.presheaf.stalk x) := Flat.stalkMap i x
    have : IsLocalHom (algebraMap (Y.presheaf.stalk (i x)) (X.presheaf.stalk x)) :=
      inferInstanceAs (IsLocalHom (i.stalkMap x).hom)
    exact Module.FaithfullyFlat.of_flat_of_isLocalHom
  rw [Scheme.Hom.stalkMap_comp]
  exact RingHom.FormallyUnramified.respectsIso.cancel_right_isIso (f.stalkMap (i x)) (i.stalkMap x)

/-- Restrict the original morphism to its unramified locus before base change. -/
theorem formallyUnramified_stalkMap_of_isPullback {i : X ⟶ Y} {g : X ⟶ W} {f : Y ⟶ Z}
    {j : W ⟶ Z} (sq : IsPullback i g f j) [LocallyOfFiniteType f] (x : X)
    (h : (f.stalkMap (i x)).hom.FormallyUnramified) : (g.stalkMap x).hom.FormallyUnramified := by
  let U : Y.Opens := ⟨_, VerticalBranch.isOpen_formallyUnramified f⟩
  have he : FormallyUnramified (U.ι ≫ f) := by
    apply HasRingHomProperty.of_stalkMap RingHom.FormallyUnramified.ofLocalizationPrime
    intro t
    exact (unramified_comp_iff U.ι f t).mpr t.property
  have : FormallyUnramified ((i ⁻¹ᵁ U).ι ≫ g) := MorphismProperty.of_isPullback
    (P := @FormallyUnramified) ((isPullback_morphismRestrict i U).paste_vert sq) he
  exact (unramified_comp_iff (i ⁻¹ᵁ U).ι g ⟨x, h⟩).mp (FormallyUnramified.stalkMap _ _)

end Stalks

variable {K D : Type} [Field K] [NumberField K] [Field D] [Algebra K D]
  {Y : Model K} {U : Y.X.Opens}

/-- Étaleness near a point of the generic fiber can be read on the stalk of
the original integral model. -/
theorem ψ_formallyUnramified_of_generic (a : Id K) (x : Y.X)
    (hx : Y.π x = (⊥ : PrimeSpectrum (𝓞 K)))
    (he : ∀ t : Y.geometricFiber K, pullback.fst Y.π (genericMap K K) t = x →
      ∃ V : (Y.geometricFiber K).Opens, t ∈ V ∧ Etale (V.ι ≫ Y.geometricEnd K a)) :
    ((Y.ψ a).stalkMap x).hom.FormallyUnramified := by
  have := genericMap_isPreimmersion K
  have : Flat (genericMap K K) := by
    apply (HasRingHomProperty.Spec_iff (P := @Flat)
      (φ := CommRingCat.ofHom (algebraMap (𝓞 K) K))).mpr
    rw [CommRingCat.hom_ofHom, RingHom.flat_algebraMap_iff]
    exact IsLocalization.flat K (𝓞 K)⁰
  obtain ⟨t, rfl⟩ : x ∈ Set.range (pullback.fst Y.π (genericMap K K)) := by
    rw [Y.range_fiberProjection]
    exact hx
  obtain ⟨V, ht, hV⟩ := he t rfl
  have h := (unramified_comp_iff V.ι (Y.geometricEnd K a) ⟨t, ht⟩).mp
    (FormallyUnramified.stalkMap _ _)
  let i := pullback.fst Y.π (genericMap K K)
  apply (unramified_comp_iff i (Y.ψ a) t).mp
  rw [show i ≫ Y.ψ a = Y.geometricEnd K a ≫ i from (Y.baseEnd_fst _ _).symm,
    Scheme.Hom.stalkMap_comp]
  exact (RingHom.FormallyUnramified.of_surjective (f := (i.stalkMap (Y.geometricEnd K a t)).hom)
    (i.stalkMap_surjective _)).comp (g := ((Y.geometricEnd K a).stalkMap t).hom) h

/-- Generic-fiber étaleness is needed only for arrows with both ends in the given open. -/
def GenericEtaleOn (Y : Model K) (U : Y.X.Opens) : Prop :=
  ∀ (a : Id K) (t : Y.geometricFiber K), pullback.fst Y.π (genericMap K K) t ∈ U →
    pullback.fst Y.π (genericMap K K) (Y.geometricEnd K a t) ∈ U →
    ∃ V : (Y.geometricFiber K).Opens, t ∈ V ∧ Etale (V.ι ≫ Y.geometricEnd K a)

theorem GenericEtaleOn.stalkMap (he : Y.GenericEtaleOn U) (a : Id K) {x : Y.X}
    (hx : Y.π x = (⊥ : PrimeSpectrum (𝓞 K))) (hU : x ∈ U) (ha : Y.ψ a x ∈ U) :
    ((Y.ψ a).stalkMap x).hom.FormallyUnramified := by
  apply ψ_formallyUnramified_of_generic a x hx
  rintro t rfl
  apply he a t hU
  exact (congrArg (fun f : Y.geometricFiber K ⟶ Y.X => f t) (Y.baseEnd_fst (genericMap K K) a)).symm ▸ ha

variable {P : Y.Pt D}

theorem GenericEtaleOn.return_stalkMap (he : Y.GenericEtaleOn U) (hP : Y.tangentPoint P ∈ U)
    (a : Y.returnSubmonoid P) : ((Y.ψ a.val).stalkMap (Y.tangentPoint P)).hom.FormallyUnramified := by
  apply he.stalkMap a.val _ hP
  · rwa [Y.return_point P a]
  · change (P.val ≫ Y.π) (closedPoint D) = _
    rw [P.property]
    exact genericMap_apply _

namespace SplitChart
variable {p : ℕ} [Fact p.Prime] {ι : D →+* ℚ_[p]} {v : Place K} {J : Type} [Fintype J]
  (C : Y.SplitChart P ι v J)

/-- The generic point of the split section projects to the prescribed point. -/
theorem projection_generic :
    C.projection (C.z (⊥ : PrimeSpectrum ℤ_[p])) = Y.tangentPoint P := by
  have h := congrArg (fun f : Spec (.of ℚ_[p]) ⟶ Y.X => f (⊥ : PrimeSpectrum ℚ_[p])) C.generic_eq
  change C.projection (C.z (sp (algebraMap ℤ_[p] ℚ_[p]) (⊥ : PrimeSpectrum ℚ_[p]))) =
    P.val (sp ι (⊥ : PrimeSpectrum ℚ_[p])) at h
  have hb : sp (algebraMap ℤ_[p] ℚ_[p]) (⊥ : PrimeSpectrum ℚ_[p]) = (⊥ : PrimeSpectrum ℤ_[p]) :=
    PrimeSpectrum.ext ((RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective _ _))
  rwa [hb, Subsingleton.elim (sp ι (⊥ : PrimeSpectrum ℚ_[p])) (closedPoint D)] at h

private theorem projection_over_generic {x : C.source}
    (hx : C.π x = (⊥ : PrimeSpectrum ℤ_[p])) :
    Y.π (C.projection x) = (⊥ : PrimeSpectrum (𝓞 K)) := by
  have hπ : Y.π (C.projection x) = Y.π (C.projection (C.z (⊥ : PrimeSpectrum ℤ_[p]))) := by
    have h : C.projection ≫ Y.π = C.π ≫ C.g := pullback.condition
    change (C.projection ≫ Y.π) x = (C.z ≫ C.projection ≫ Y.π) (⊥ : PrimeSpectrum ℤ_[p])
    rw [h, ← Category.assoc, C.section_eq, Category.id_comp]
    exact congrArg C.g hx
  rw [hπ, C.projection_generic]
  change (P.val ≫ Y.π) (closedPoint D) = _
  rw [P.property]
  exact genericMap_apply _

theorem baseEnd_stalkMap (a : Id K) (x : C.source)
    (h : ((Y.ψ a).stalkMap (C.projection x)).hom.FormallyUnramified) :
    ((Y.baseEnd C.g a).stalkMap x).hom.FormallyUnramified := by
  have : LocallyOfFiniteType (Y.ψ a ≫ Y.π) := by rw [Y.over]; infer_instance
  have := locallyOfFiniteType_of_comp (Y.ψ a) Y.π
  exact formallyUnramified_stalkMap_of_isPullback (Y.isPullback_baseEnd C.g a) x h

/-- On the generic section itself, no condition on the reduction is necessary. -/
theorem generic_section_stalkMap (he : Y.GenericEtaleOn U) (hP : Y.tangentPoint P ∈ U)
    (a : Y.returnSubmonoid P) :
    ((Y.baseEnd C.g a.val).stalkMap (C.z (⊥ : PrimeSpectrum ℤ_[p]))).hom.FormallyUnramified := by
  apply C.baseEnd_stalkMap
  rw [C.projection_generic]
  exact he.return_stalkMap hP a

/-- Every return operator is unramified at generic-fiber generizations of the center. -/
theorem generic_stalkMap (he : Y.GenericEtaleOn U) (hU : C.projection C.y ∈ U)
    (a : Y.returnSubmonoid P) (x : C.source) (hx : x ⤳ C.y)
    (hπ : C.π x = (⊥ : PrimeSpectrum ℤ_[p])) :
    ((Y.baseEnd C.g a.val).stalkMap x).hom.FormallyUnramified := by
  apply C.baseEnd_stalkMap
  apply he.stalkMap a.val (C.projection_over_generic hπ)
    ((hx.map C.projection.continuous).mem_open U.isOpen hU)
  have ha := hx.map (Y.baseEnd C.g a.val).continuous
  rw [C.closed_fixed a] at ha
  have heq : C.projection (Y.baseEnd C.g a.val x) = Y.ψ a.val (C.projection x) :=
    congrArg (fun f : C.source ⟶ Y.X => f x) (Y.baseEnd_fst C.g a.val)
  rw [← heq]
  exact (ha.map C.projection.continuous).mem_open U.isOpen hU

variable [IsProper Y.π]

/-- The Frobenius lift has a singleton special fiber at the center, so
unramifiedness survives passage to the completed chart. -/
theorem lift_formallyUnramified (he : Y.GenericEtaleOn U) (hU : C.projection C.y ∈ U)
    (Q : Ideal (MvPowerSeries J ℤ_[p])) [Q.IsPrime] (hp : (p : MvPowerSeries J ℤ_[p]) ∉ Q) :
    let f := (C.chart.coordEnd (Y.baseEnd_snd C.g C.prime.val) (C.closed_fixed C.prime)).toRingHom
    (Localization.localRingHom (Q.comap f) Q f rfl).FormallyUnramified := by
  have : IsFinite C.lift := Y.isFinite_baseEnd_of_specializes v C.g fun s => by
    rw [← C.center]
    exact (specializes_closedPoint s).map C.g.continuous
  exact C.chart.coordEnd_formallyUnramified (Y.baseEnd_snd C.g C.prime.val)
    (C.closed_fixed C.prime) C.preimage_center (C.generic_stalkMap he hU C.prime) Q hp

theorem jacobian_prime_eq_p_smul [DecidableEq J] (he : Y.GenericEtaleOn U)
    (hU : C.projection C.y ∈ U) :
    ∃ A : Matrix J J ℤ_[p], IsUnit A.det ∧ jacobian (C.series C.prime) = (p : ℤ_[p]) • A := by
  obtain ⟨A, hA⟩ := FormalUnramified.jacobian_eq_p_smul
    (C.chart.coordEnd (Y.baseEnd_snd C.g C.prime.val) (C.closed_fixed C.prime))
    C.reduction (C.lift_formallyUnramified he hU)
  exact ⟨A, (Matrix.isUnit_iff_isUnit_det _).mp A.isUnit, hA⟩

end SplitChart

#print axioms formallyUnramified_stalkMap_of_isPullback
#print axioms GenericEtaleOn.stalkMap
#print axioms GenericEtaleOn.return_stalkMap
#print axioms SplitChart.generic_section_stalkMap
#print axioms SplitChart.generic_stalkMap
#print axioms SplitChart.lift_formallyUnramified
#print axioms SplitChart.jacobian_prime_eq_p_smul
end TorsionFields.Geometry.Model
