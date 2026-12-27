import Research.Geometry.UniformReturns
import Research.Geometry.StableClosure
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.RingTheory.RingHom.FaithfullyFlat

/-! Passing between an arithmetic model, its generic fiber and the normalization
of a single component. Only the generic fiber is normalized. -/
noncomputable section
namespace TorsionFields.Geometry.Model
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField TopologicalSpace
open VerticalBranch CoprimeLifting

variable {K : Type} [Field K] [NumberField K] (Y : Model K)

section GenericFiber

private lemma flat_stalkMap_iso {X Z : Scheme.{0}} (f : X ⟶ Z) [Flat f] [IsPreimmersion f]
    (x : X) : IsIso (f.stalkMap x) := by
  have hf := Flat.stalkMap f x
  let := (f.stalkMap x).hom.toAlgebra
  have : Module.Flat (Z.presheaf.stalk (f x)) (X.presheaf.stalk x) := hf
  have : IsLocalHom (algebraMap (Z.presheaf.stalk (f x)) (X.presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom (f.stalkMap x).hom)
  have h : (f.stalkMap x).hom.FaithfullyFlat := Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact (ConcreteCategory.isIso_iff_bijective _).mpr ⟨h.injective, f.stalkMap_surjective x⟩

private lemma flat_genericMap (K : Type) [Field K] [NumberField K] : Flat (genericMap K K) :=
  Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr (inferInstanceAs (Module.Flat (𝓞 K) K)))

lemma genericProjection_stalkMap_iso (x : Y.geometricFiber K) :
    IsIso ((pullback.fst Y.π (genericMap K K)).stalkMap x) := by
  have := genericMap_isPreimmersion K
  have := flat_genericMap K
  exact flat_stalkMap_iso _ x

lemma geometricFiber_self_reduced [IsReduced Y.X] : IsReduced (Y.geometricFiber K) := by
  refine @isReduced_of_isReduced_stalk (Y.geometricFiber K) ?_
  intro x
  have := Y.genericProjection_stalkMap_iso x
  let i := inv ((pullback.fst Y.π (genericMap K K)).stalkMap x)
  exact isReduced_of_injective i.hom (ConcreteCategory.bijective_of_isIso i).1

/-- The arithmetic smooth locus restricts to the smooth locus over the fraction field. -/
lemma genericProjection_mem_smoothLocus (x : Y.geometricFiber K) :
    pullback.fst Y.π (genericMap K K) x ∈ Y.π.smoothLocus ↔
      x ∈ (pullback.snd Y.π (genericMap K K)).smoothLocus := by
  have := genericMap_isPreimmersion K
  have := flat_genericMap K
  have := Y.genericProjection_stalkMap_iso x
  have := flat_stalkMap_iso (genericMap K K) (pullback.snd Y.π (genericMap K K) x)
  rw [Scheme.Hom.mem_smoothLocus, Scheme.Hom.mem_smoothLocus]
  trans ((pullback.fst Y.π (genericMap K K) ≫ Y.π).stalkMap x).hom.FormallySmooth
  · rw [Scheme.Hom.stalkMap_comp]
    exact (RingHom.FormallySmooth.respectsIso.cancel_right_isIso _
      ((pullback.fst Y.π (genericMap K K)).stalkMap x)).symm
  · rw [pullback.condition, Scheme.Hom.stalkMap_comp]
    exact RingHom.FormallySmooth.respectsIso.cancel_left_isIso
      ((genericMap K K).stalkMap _) _

lemma genericPoint_mem_model_smoothLocus [IsReduced Y.X] {x : Y.geometricFiber K}
    (hx : x ∈ genericPoints (Y.geometricFiber K)) :
    pullback.fst Y.π (genericMap K K) x ∈ Y.π.smoothLocus := by
  have := Y.geometricFiber_self_reduced
  have := Y.geometricFiber_noetherian K
  rw [Y.genericProjection_mem_smoothLocus]
  let t := pullback.snd Y.π (genericMap K K)
  obtain ⟨U, hU, hne, hsub⟩ := NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent
    (closure {x}) hx
  obtain ⟨p, hp, hU'⟩ := t.dense_smoothLocus_of_perfectField.exists_mem_open hU hne
  exact (specializes_iff_mem_closure.mpr (hsub hU')).mem_open t.smoothLocus.isOpen hp

end GenericFiber

section NormalProjection

variable {X Z : Scheme.{0}}

lemma openImmersion_on_smaller_open (f : Z ⟶ X) {U V : Z.Opens} (h : U ≤ V)
    [IsOpenImmersion (V.ι ≫ f)] : IsOpenImmersion (U.ι ≫ f) := by
  rw [← Scheme.homOfLE_ι_assoc Z h]
  infer_instance

private lemma openImmersion_restrict_of_le (f : Z ⟶ X) {U V : X.Opens} (h : U ≤ V)
    [IsIso (f ∣_ V)] : IsOpenImmersion (f ∣_ U) := by
  have : IsOpenImmersion ((f ∣_ U) ≫ X.homOfLE h) := by
    rw [morphismRestrict_homOfLE]
    infer_instance
  exact IsOpenImmersion.of_comp _ (X.homOfLE h)

private lemma component_iso_on_open [IsReduced X] {x : X} {U : X.Opens}
    (h : (U : Set X) ⊆ closure {x}) : IsIso (pointClosureι x ∣_ U) := by
  have : Surjective (pointClosureι x ∣_ U) := by
    constructor
    intro p
    obtain ⟨q, hq⟩ := (show p.val ∈ Set.range (pointClosureι x) by
      rw [range_pointClosureι]; exact h p.property)
    have hp : q ∈ pointClosureι x ⁻¹ᵁ U := by rw [Scheme.Hom.mem_preimage, hq]; exact p.property
    exact ⟨⟨q, hp⟩, Subtype.ext ((morphismRestrict_base_coe _ _ _).trans hq)⟩
  exact isIso_of_isClosedImmersion_of_surjective _

variable {L : Type} [Field L] [NumberField L] [Algebra K L]

omit [NumberField L] in
lemma normalProjection_generic (x : Y.geometricFiber L) :
    Y.normalProjection x (_root_.genericPoint (Y.normalComponent x)) = x := by
  exact (congrArg (pointClosureι x) (map_generic (normalMap (pointClosure x)))).trans
    (pointClosureι_generic x)

/-- Over an open meeting just this component the closed immersion of its reduced
closure is an isomorphism. Shrink also to the birational isomorphism locus. -/
theorem normalProjection_openImmersion [IsReduced (Y.geometricFiber L)]
    {x : Y.geometricFiber L} (hx : x ∈ genericPoints (Y.geometricFiber L)) :
    ∃ V : (Y.geometricFiber L).Opens, x ∈ V ∧ (V : Set (Y.geometricFiber L)) ⊆ closure {x} ∧
      IsOpenImmersion ((Y.normalProjection x ⁻¹ᵁ V).ι ≫ Y.normalProjection x) := by
  have := Y.geometricFiber_noetherian L
  have := Y.normalMap_finite x
  obtain ⟨A, hA, ⟨z, hz⟩, hsub⟩ := NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent
    (closure {x}) hx
  obtain ⟨W, hd, hi⟩ := normalMap_iso_open (pointClosure x)
  obtain ⟨B, hB, he⟩ := (pointClosureι x).isEmbedding.isInducing.isOpen_iff.mp W.isOpen
  have hxB : x ∈ B := by
    rw [← pointClosureι_generic x, ← Set.mem_preimage, he]
    obtain ⟨p, hp⟩ := hd.nonempty
    exact (genericPoint_specializes p).mem_open W.isOpen hp
  let V : (Y.geometricFiber L).Opens := ⟨A ∩ B, hA.inter hB⟩
  have hV : (V : Set (Y.geometricFiber L)) ⊆ closure {x} := Set.inter_subset_left.trans hsub
  have hW : pointClosureι x ⁻¹ᵁ V ≤ W := by
    intro p hp
    rw [← SetLike.mem_coe, ← he]
    exact hp.2
  refine ⟨V, ⟨(specializes_iff_mem_closure.mpr (hsub hz)).mem_open hA hz, hxB⟩, hV, ?_⟩
  have hι := component_iso_on_open hV
  have hn := openImmersion_restrict_of_le (normalMap (pointClosure x)) hW
  have : IsOpenImmersion (Y.normalProjection x ∣_ V) := by
    rw [normalProjection, morphismRestrict_comp]
    exact @IsOpenImmersion.comp _ _ _ _ _ hn (IsOpenImmersion.of_isIso (pointClosureι x ∣_ V))
  rw [← morphismRestrict_ι]
  infer_instance

end NormalProjection

#print axioms genericPoint_mem_model_smoothLocus
#print axioms normalProjection_openImmersion
end TorsionFields.Geometry.Model
