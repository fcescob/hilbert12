import Research.Geometry.StableClosureBase
import Research.Geometry.StableImage

/-! Base change, points and fields of closed subsystems.  The generic fiber
of the reduced closure has precisely the prescribed topological closure. -/
noncomputable section
namespace TorsionFields.Geometry
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Topology
open scoped nonZeroDivisors

variable {K : Type} [Field K] [NumberField K]

lemma genericMap_apply {F : Type} [Field F] [Algebra K F] (x : Spec (CommRingCat.of F)) :
    genericMap K F x = (⊥ : PrimeSpectrum (𝓞 K)) := by
  rw [Subsingleton.elim x (⊥ : PrimeSpectrum F)]
  apply PrimeSpectrum.ext
  let i := (algebraMap K F).comp (algebraMap (𝓞 K) K)
  exact (RingHom.injective_iff_ker_eq_bot i).mp
    ((algebraMap K F).injective.comp RingOfIntegers.coe_injective)

/-- Over `K` itself the projection to the integral scheme is an embedding. -/
lemma genericMap_isPreimmersion (K : Type) [Field K] [NumberField K] :
    IsPreimmersion (genericMap K K) :=
  IsPreimmersion.of_isLocalization (R := 𝓞 K) (S := K) (𝓞 K)⁰

namespace Model
namespace ClosedSubsystem
variable {Y : Model K} (j : Y.ClosedSubsystem)

section ChangeBase
variable {T : Scheme.{0}} (g : T ⟶ Base K)

/-- The inclusion after arbitrary base change. -/
def baseMap : pullback j.model.π g ⟶ pullback Y.π g :=
  pullback.lift (pullback.fst j.model.π g ≫ j.ι) (pullback.snd j.model.π g)
    (by rw [Category.assoc, j.over, pullback.condition])

@[reassoc (attr := simp)] lemma baseMap_fst :
    j.baseMap g ≫ pullback.fst Y.π g = pullback.fst j.model.π g ≫ j.ι :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)] lemma baseMap_snd :
    j.baseMap g ≫ pullback.snd Y.π g = pullback.snd j.model.π g :=
  pullback.lift_snd _ _ _

lemma isPullback_baseMap :
    IsPullback (pullback.fst j.model.π g) (j.baseMap g) j.ι (pullback.fst Y.π g) := by
  refine .of_bot ?_ (j.baseMap_fst g).symm (.of_hasPullback Y.π g)
  rw [j.baseMap_snd, j.over]
  exact .of_hasPullback _ _

instance baseMap_closed : IsClosedImmersion (j.baseMap g) :=
  MorphismProperty.of_isPullback (P := @IsClosedImmersion) (j.isPullback_baseMap g) j.immersion

theorem range_baseMap : Set.range (j.baseMap g) = pullback.fst Y.π g ⁻¹' Set.range j.ι := by
  simpa only [Set.preimage_univ, Set.image_univ] using
    Scheme.image_preimage_eq_of_isPullback (j.isPullback_baseMap g) Set.univ

@[reassoc] theorem baseMap_equivariant (a : Id K) :
    j.model.baseEnd g a ≫ j.baseMap g = j.baseMap g ≫ Y.baseEnd g a := by
  apply pullback.hom_ext <;> simp [j.equivariant]

/-- The maps on the subsystem are onto exactly when the ambient maps
are onto its image. -/
theorem baseEnd_surjective_iff (a : Id K) :
    Function.Surjective (j.model.baseEnd g a) ↔
      Y.baseEnd g a '' Set.range (j.baseMap g) = Set.range (j.baseMap g) := by
  rw [← Set.range_comp]
  change _ ↔ Set.range (j.baseMap g ≫ Y.baseEnd g a) = _
  rw [← j.baseMap_equivariant]
  constructor
  · intro h
    exact Set.Subset.antisymm (Set.range_comp_subset_range (j.model.baseEnd g a) (j.baseMap g)) (by
      rintro _ ⟨x, rfl⟩
      obtain ⟨y, rfl⟩ := h x
      exact ⟨y, rfl⟩)
  · intro h x
    obtain ⟨y, hy⟩ := h.ge (Set.mem_range_self x)
    exact ⟨y, (j.baseMap g).isEmbedding.injective hy⟩

end ChangeBase

lemma dim_le : j.model.dim ≤ Y.dim :=
  (j.baseMap (genericMap K K)).isEmbedding.isInducing.topologicalKrullDim_le

theorem dim_eq (F : Type) [Field F] [Algebra K F] :
    j.model.dim = topologicalKrullDim (Set.range (j.baseMap (genericMap K F))) := by
  rw [← j.model.geometricFiber_dim F]
  exact IsHomeomorph.topologicalKrullDim_eq _
    (j.baseMap (genericMap K F)).isEmbedding.toHomeomorph.isHomeomorph

section Points
variable {F E : Type} [Field F] [Field E] [Algebra K F] [Algebra K E]

/-- Regard a subsystem point as a point of the ambient model. -/
def push (P : j.model.Pt F) : Y.Pt F :=
  ⟨P.val ≫ j.ι, by rw [Category.assoc, j.over, P.property]⟩

lemma push_injective : Function.Injective (j.push (F := F)) := by
  intro P Q e
  exact Subtype.ext ((cancel_mono j.ι).mp (congrArg Subtype.val e))

lemma push_act (a : Id K) (P : j.model.Pt F) : j.push (j.model.act a P) = Y.act a (j.push P) := by
  apply Subtype.ext
  simp only [act, push, Category.assoc, j.equivariant]

lemma push_change (i : F →ₐ[K] E) (P : j.model.Pt F) :
    j.push (j.model.change i P) = Y.change i (j.push P) := Subtype.ext (Category.assoc ..)

lemma geometricSection_push (P : j.model.Pt F) :
    Y.geometricSection (j.push P) = j.model.geometricSection P ≫ j.baseMap (genericMap K F) := by
  apply pullback.hom_ext <;> simp [geometricSection, push]

lemma geometricPoint_push (P : j.model.Pt F) :
    Y.geometricPoint (j.push P) = j.baseMap (genericMap K F) (j.model.geometricPoint P) := by
  rw [geometricPoint, j.geometricSection_push]
  rfl

/-- A field-valued point factors through the closed subsystem if and only if
its underlying point does, without assuming the field algebraically closed. -/
theorem mem_range_push_iff (P : Y.Pt F) (x : Spec (CommRingCat.of F)) :
    P ∈ Set.range j.push ↔ P.val x ∈ Set.range j.ι := by
  constructor
  · rintro ⟨Q, rfl⟩
    exact ⟨Q.val x, rfl⟩
  · intro h
    obtain ⟨Q, hQ⟩ := StableClosure.exists_lift j.ι P.val (by
      rintro _ ⟨y, rfl⟩
      rwa [Subsingleton.elim y x])
    exact ⟨⟨Q, by rw [← j.over, ← Category.assoc, hQ, P.property]⟩, Subtype.ext hQ⟩

theorem range_push : Set.range (j.push (F := F)) =
    Y.geometricPoint ⁻¹' Set.range (j.baseMap (genericMap K F)) := by
  ext P
  rw [j.mem_range_push_iff P (IsLocalRing.closedPoint F), j.range_baseMap]
  change _ ↔ (Y.geometricSection P ≫ pullback.fst Y.π (genericMap K F))
    (IsLocalRing.closedPoint F) ∈ Set.range j.ι
  rw [geometricSection, pullback.lift_fst]

variable [Algebra K ℂ]

/-- On an affine neighbourhood all functions of the closed subscheme lift,
and evaluation commutes with the pullback of a coordinate. -/
theorem pointField_push (P : j.model.Pt ℂ) : Y.pointField (j.push P) = j.model.pointField P := by
  obtain ⟨U, hU, h⟩ := Y.exists_affine_nhds (j.push P)
  have hp : ⊤ ≤ P.val ⁻¹ᵁ (j.ι ⁻¹ᵁ U) := h
  rw [Y.pointField_eq_adjoin _ hU h, j.model.pointField_eq_adjoin _ (hU.preimage j.ι) hp]
  have he (s : Γ(Y.X, U)) : Y.evalAt (j.push P) U h s =
      j.model.evalAt P (j.ι ⁻¹ᵁ U) hp ((j.ι.app U).hom s) := by
    simp only [evalAt, push, Scheme.Hom.comp_appLE]
    rfl
  congr 1
  ext z
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨_, (he s).symm⟩
  · rintro ⟨s, rfl⟩
    obtain ⟨t, rfl⟩ := j.ι.app_surjective U hU s
    exact ⟨t, he t⟩

lemma defined_push (P : j.model.Pt ℂ) : Y.Defined (j.push P) ↔ j.model.Defined P := by
  rw [Y.defined_iff, j.model.defined_iff, j.pointField_push]

lemma finiteOrbit_push (P : j.model.Pt ℂ) : Y.FiniteOrbit (j.push P) ↔ j.model.FiniteOrbit P := by
  unfold FiniteOrbit
  simp_rw [← j.push_act]
  rw [← Function.comp_def j.push (fun a ↦ j.model.act a P), Set.range_comp]
  exact Set.finite_image_iff j.push_injective.injOn

lemma periodic_push (P : j.model.Pt ℂ) : Y.Periodic (j.push P) ↔ j.model.Periodic P := by
  simp only [Periodic, Period, ← j.push_act, j.push_injective.eq_iff]

/-- The field on a closed subsystem is exactly the compositum on its image. -/
theorem fieldOf_eq (p : j.model.Pt ℂ → Prop) (q : Y.Pt ℂ → Prop)
    (h : ∀ P, q (j.push P) ↔ p P) :
    j.model.fieldOf p = Y.fieldOf (fun P ↦ q P ∧ P ∈ Set.range j.push) := by
  apply le_antisymm
  · rw [j.model.fieldOf_le_iff]
    intro P hd hp
    rw [← j.pointField_push]
    exact (Y.fieldOf_le_iff _ _).mp le_rfl _ ((j.defined_push P).mpr hd)
      ⟨(h P).mpr hp, Set.mem_range_self P⟩
  · rw [Y.fieldOf_le_iff]
    rintro _ hd ⟨hq, P, rfl⟩
    rw [j.pointField_push]
    exact (j.model.fieldOf_le_iff _ _).mp le_rfl _ ((j.defined_push P).mp hd) ((h P).mp hq)

theorem finiteField_eq : j.model.finiteField =
    Y.fieldOf (fun P ↦ Y.FiniteOrbit P ∧ P ∈ Set.range j.push) :=
  j.fieldOf_eq _ _ j.finiteOrbit_push

theorem periodicField_eq : j.model.periodicField =
    Y.fieldOf (fun P ↦ Y.Periodic P ∧ P ∈ Set.range j.push) :=
  j.fieldOf_eq _ _ j.periodic_push

theorem periodicField_le : j.model.periodicField ≤ Y.periodicField := by
  rw [j.periodicField_eq, Y.fieldOf_le_iff]
  exact fun P hd hp ↦ (Y.periodicField_le _).mp le_rfl P hd hp.1

theorem finiteField_le : j.model.finiteField ≤ Y.finiteField := by
  rw [j.finiteField_eq, Y.fieldOf_le_iff]
  exact fun P hd hp ↦ (Y.fieldOf_le_iff Y.FiniteOrbit _).mp le_rfl P hd hp.1

end Points
#print axioms range_baseMap
#print axioms range_push
#print axioms pointField_push
#print axioms periodicField_le
#print axioms finiteField_le
end ClosedSubsystem

variable (Y : Model K)

theorem range_fiberProjection (F : Type) [Field F] [Algebra K F] :
    Set.range (pullback.fst Y.π (genericMap K F)) = Y.π ⁻¹' {(⊥ : PrimeSpectrum (𝓞 K))} := by
  have h : Set.range (genericMap K F) = {(⊥ : PrimeSpectrum (𝓞 K))} := by
    refine Set.Subset.antisymm (Set.range_subset_iff.mpr fun x ↦ genericMap_apply x) ?_
    exact Set.singleton_subset_iff.mpr ⟨default, genericMap_apply _⟩
  simpa only [Set.preimage_univ, Set.image_univ, h] using
    Scheme.image_preimage_eq_of_isPullback (IsPullback.of_hasPullback Y.π (genericMap K F)).flip Set.univ

lemma dense_genericLocus : Dense (Y.π ⁻¹' {(⊥ : PrimeSpectrum (𝓞 K))}) := by
  intro x
  have hs : (⊥ : PrimeSpectrum (𝓞 K)) ⤳ Y.π x := (PrimeSpectrum.le_iff_specializes _ _).mp bot_le
  obtain ⟨y, hy, he⟩ := Flat.generalizingMap Y.π hs
  exact closure_mono (Set.singleton_subset_iff.mpr (show y ∈ Y.π ⁻¹' {(⊥ : PrimeSpectrum (𝓞 K))} from he))
    (specializes_iff_mem_closure.mp hy)

/-- Pulling the integral image back to any generic extension gives the
inverse image of the closure, not the closure of a set of rational points. -/
theorem range_baseMap_stableClosure (S : Set Y.X) (hη : S ⊆ Y.π ⁻¹' {(⊥ : PrimeSpectrum (𝓞 K))})
    (hs : ∀ a, Set.MapsTo (Y.ψ a) S S) (F : Type) [Field F] [Algebra K F] :
    Set.range ((Y.stableClosure S hη hs).baseMap (genericMap K F)) =
      pullback.fst Y.π (genericMap K F) ⁻¹' closure S := by
  rw [ClosedSubsystem.range_baseMap, Y.range_stableClosure]

theorem generic_range_stableClosure (S : Set Y.X) (hη : S ⊆ Y.π ⁻¹' {(⊥ : PrimeSpectrum (𝓞 K))})
    (hs : ∀ a, Set.MapsTo (Y.ψ a) S S) :
    Set.range ((Y.stableClosure S hη hs).baseMap (genericMap K K)) =
      closure (pullback.fst Y.π (genericMap K K) ⁻¹' S) := by
  have := genericMap_isPreimmersion K
  rw [Y.range_baseMap_stableClosure,
    (pullback.fst Y.π (genericMap K K)).isEmbedding.closure_eq_preimage_closure_image,
    Set.image_preimage_eq_of_subset (hη.trans (Y.range_fiberProjection K).ge)]

theorem generic_image_stableClosure (S : Set Y.X) (hη : S ⊆ Y.π ⁻¹' {(⊥ : PrimeSpectrum (𝓞 K))})
    (hs : ∀ a, Set.MapsTo (Y.ψ a) S S) (F : Type) [Field F] [Algebra K F] :
    pullback.fst Y.π (genericMap K F) '' Set.range ((Y.stableClosure S hη hs).baseMap (genericMap K F)) =
      closure S ∩ Y.π ⁻¹' {(⊥ : PrimeSpectrum (𝓞 K))} := by
  rw [Y.range_baseMap_stableClosure, Set.image_preimage_eq_inter_range, Y.range_fiberProjection]

variable (S : Set Y.genericFiber) (hs : ∀ a, Set.MapsTo (Y.genericEnd a) S S)

/-- Equivalently, start with an invariant set inside the generic fiber. -/
def restrictGeneric : Y.ClosedSubsystem := by
  let p := pullback.fst Y.π (genericMap K K)
  refine Y.stableClosure (p '' S) ((Set.image_subset_range _ _).trans (Y.range_fiberProjection K).le) ?_
  rintro a _ ⟨x, hx, rfl⟩
  refine ⟨_, hs a hx, ?_⟩
  change (Y.genericEnd a ≫ pullback.fst Y.π (genericMap K K)) x = _
  rw [Y.genericEnd_fst]
  rfl

theorem range_restrictGeneric : Set.range (Y.restrictGeneric S hs).ι =
    closure (pullback.fst Y.π (genericMap K K) '' S) := by
  unfold restrictGeneric
  apply range_stableClosure

instance restrictGeneric_reduced : AlgebraicGeometry.IsReduced (Y.restrictGeneric S hs).model.X := by
  unfold restrictGeneric
  apply stableClosure_reduced

theorem range_baseMap_restrictGeneric :
    Set.range ((Y.restrictGeneric S hs).baseMap (genericMap K K)) = closure S := by
  have := genericMap_isPreimmersion K
  rw [ClosedSubsystem.range_baseMap, Y.range_restrictGeneric]
  exact ((pullback.fst Y.π (genericMap K K)).isEmbedding.closure_eq_preimage_closure_image S).symm

theorem dim_restrictGeneric : (Y.restrictGeneric S hs).model.dim = topologicalKrullDim (closure S) := by
  rw [ClosedSubsystem.dim_eq _ K, Y.range_baseMap_restrictGeneric]

/-- Projection from an extended generic fiber to the fiber over `K`. -/
def geometricToGeneric (F : Type) [Field F] [Algebra K F] : Y.geometricFiber F ⟶ Y.genericFiber :=
  pullback.lift (pullback.fst Y.π (genericMap K F))
    (pullback.snd Y.π (genericMap K F) ≫ StableImage.fieldMap K F) (by
      rw [pullback.condition, Category.assoc]
      unfold StableImage.fieldMap genericMap
      rw [← Spec.map_comp]
      rfl)

@[reassoc (attr := simp)] lemma geometricToGeneric_fst (F : Type) [Field F] [Algebra K F] :
    Y.geometricToGeneric F ≫ pullback.fst Y.π (genericMap K K) =
      pullback.fst Y.π (genericMap K F) := pullback.lift_fst _ _ _

theorem range_baseMap_restrictGeneric_field (F : Type) [Field F] [Algebra K F] :
    Set.range ((Y.restrictGeneric S hs).baseMap (genericMap K F)) =
      Y.geometricToGeneric F ⁻¹' closure S := by
  rw [← Y.range_baseMap_restrictGeneric S hs, ClosedSubsystem.range_baseMap,
    ClosedSubsystem.range_baseMap, ← Set.preimage_comp]
  change _ = (Y.geometricToGeneric F ≫ pullback.fst Y.π (genericMap K K)) ⁻¹' _
  rw [Y.geometricToGeneric_fst]

/-- Induction form: a closed invariant generic subsystem gives an actual
proper reduced model of that dimension and with the smaller periodic field. -/
theorem exists_closedSubsystem [IsProper Y.π] [Algebra K ℂ] (hS : IsClosed S)
    (h : ∀ a, Set.MapsTo (Y.genericEnd a) S S) :
    ∃ j : Y.ClosedSubsystem, AlgebraicGeometry.IsReduced j.model.X ∧ IsProper j.model.π ∧
      (∀ (F : Type) [Field F] [Algebra K F],
        Set.range (j.baseMap (genericMap K F)) = Y.geometricToGeneric F ⁻¹' S) ∧
      j.model.dim = topologicalKrullDim S ∧ j.model.periodicField ≤ Y.periodicField := by
  refine ⟨Y.restrictGeneric S h, Y.restrictGeneric_reduced S h, inferInstance, ?_, ?_,
    ClosedSubsystem.periodicField_le _⟩
  · intro F _ _
    rw [Y.range_baseMap_restrictGeneric_field, hS.closure_eq]
  · rw [Y.dim_restrictGeneric, hS.closure_eq]

#print axioms range_baseMap_stableClosure
#print axioms range_baseMap_restrictGeneric
#print axioms dim_restrictGeneric
#print axioms exists_closedSubsystem
end Model
end TorsionFields.Geometry
