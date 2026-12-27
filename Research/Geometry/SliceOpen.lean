import Research.Geometry.BranchCofinite
import Research.Geometry.StableClosure
import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-! Smooth and étale neighborhoods on integral arithmetic slices. -/
noncomputable section
namespace TorsionFields.Geometry.SliceOpen
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField CoprimeLifting

variable {X Y Z : Scheme.{0}}

section Generic

variable [IsIntegral X] [IsIntegral Z]

private lemma flat_map_generic (f : X ⟶ Z) [Flat f] :
    f (genericPoint X) = genericPoint Z := by
  obtain ⟨x, _, hx⟩ := Flat.generalizingMap f (genericPoint_specializes (f (genericPoint X)))
  have hs := (genericPoint_specializes x).map f.continuous
  rw [hx] at hs
  exact (hs.antisymm (genericPoint_specializes _)).eq

private lemma field_stalk {z : Z} (hz : z = genericPoint Z) : IsField (Z.presheaf.stalk z) := by
  subst z
  exact Field.toIsField Z.functionField

private lemma charZero_stalk [CharZero Z.functionField] {z : Z} (hz : z = genericPoint Z) :
    CharZero (Z.presheaf.stalk z) := by
  subst z
  exact ‹CharZero Z.functionField›

/-- The extension of function fields is separably generated, and is finite
separable when the map is quasi-finite at the generic point. -/
private lemma generic_stalk [CharZero Z.functionField] (f : X ⟶ Z) [LocallyOfFiniteType f]
    (hf : f (genericPoint X) = genericPoint Z) :
    (f.stalkMap (genericPoint X)).hom.FormallySmooth ∧
      (f.QuasiFiniteAt (genericPoint X) → (f.stalkMap (genericPoint X)).hom.FormallyUnramified) := by
  let R := Z.presheaf.stalk (f (genericPoint X))
  let : Field R := (field_stalk hf).toField
  have : CharZero R := charZero_stalk hf
  let := (f.stalkMap (genericPoint X)).hom.toAlgebra
  have : Algebra.EssFiniteType R X.functionField := LocallyOfFiniteType.stalkMap f _
  refine ⟨Algebra.FormallySmooth.of_perfectField (K := R) (L := X.functionField), fun hq ↦ ?_⟩
  have : Algebra.QuasiFinite R X.functionField := hq
  have : Module.Finite R X.functionField := .of_quasiFinite
  exact Algebra.FormallyUnramified.of_isSeparable R X.functionField

/-- At the generic point it suffices to check quasi-finiteness: both the smooth
and the unramified loci are open on the original scheme. -/
lemma exists_etale_open_of_quasiFiniteAt [CharZero Z.functionField] (f : X ⟶ Z)
    [IsDominant f] [LocallyOfFinitePresentation f] (hq : f.QuasiFiniteAt (genericPoint X)) :
    ∃ U : X.Opens, genericPoint X ∈ U ∧ Etale (U.ι ≫ f) := by
  obtain ⟨hs, he⟩ := generic_stalk f (map_generic f)
  let V : X.Opens := ⟨_, VerticalBranch.isOpen_formallyUnramified f⟩
  let U := f.smoothLocus ⊓ V
  refine ⟨U, ⟨hs, he hq⟩, ?_⟩
  have : Smooth (U.ι ≫ f) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
    exact top_unique fun x _ ↦ x.property.1
  have : FormallyUnramified (U.ι ≫ f) := by
    apply HasRingHomProperty.of_stalkMap RingHom.FormallyUnramified.ofLocalizationPrime
    intro x
    rw [Scheme.Hom.stalkMap_comp]
    exact (RingHom.FormallyUnramified.respectsIso.cancel_right_isIso (f.stalkMap (U.ι x))
      (U.ι.stalkMap x)).mpr x.property.2
  exact Etale.of_formallyUnramified_of_flat _

end Generic

section Arithmetic

variable {K : Type} [Field K] [NumberField K]

private lemma charZero_base (K : Type) [Field K] [NumberField K] :
    CharZero (Base K).functionField := by
  have : Nonempty (⊤ : (Base K).Opens) := ⟨⟨genericPoint (Base K), trivial⟩⟩
  let e := (Scheme.ΓSpecIso (CommRingCat.of (𝓞 K))).inv
  let i := (e ≫ (Base K).germToFunctionField ⊤).hom
  have hi : Function.Injective i := ((Base K).germToFunctionField_injective ⊤).comp
    (ConcreteCategory.bijective_of_isIso e).1
  exact charZero_of_injective_ringHom hi

variable [IsIntegral Z]

/-- Smoothness near the horizontal generic point, on the integer model itself. -/
theorem exists_smooth_open (ρ : Z ⟶ Base K) [Flat ρ] [LocallyOfFiniteType ρ] :
    ∃ W : Z.Opens, genericPoint Z ∈ W ∧ Smooth (W.ι ≫ ρ) := by
  have := charZero_base K
  refine ⟨ρ.smoothLocus, (generic_stalk ρ (flat_map_generic ρ)).1, ?_⟩
  rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
  exact top_unique fun x _ ↦ x.property

private lemma charZero_functionField (ρ : Z ⟶ Base K) [Flat ρ] : CharZero Z.functionField := by
  have := charZero_base K
  have h := flat_map_generic ρ
  let : Field ((Base K).presheaf.stalk (ρ (genericPoint Z))) := (field_stalk h).toField
  have := charZero_stalk h
  exact charZero_of_injective_ringHom (ρ.stalkMap (genericPoint Z)).hom.injective

/-- Over the generic point, surjectivity on stalks already gives an isomorphism. -/
private lemma generic_stalk_iso (i : Y ⟶ Z) [IsPreimmersion i] {y : Y}
    (hy : i y = genericPoint Z) : IsIso (i.stalkMap y) := by
  let : Field (Z.presheaf.stalk (i y)) := (field_stalk hy).toField
  exact (ConcreteCategory.isIso_iff_bijective _).mpr
    ⟨(i.stalkMap y).hom.injective, i.stalkMap_surjective y⟩

variable [IsIntegral X]

/-- Quasi-finiteness at the generic point descends from the generic fiber.
Only the square with the first projections is needed. -/
lemma quasiFiniteAt_generic (π : X ⟶ Base K) (ρ : Z ⟶ Base K) [Flat π]
    (f : X ⟶ Z) [IsDominant f]
    (fK : pullback π (genericMap K K) ⟶ pullback ρ (genericMap K K)) [LocallyQuasiFinite fK]
    (hK : fK ≫ pullback.fst ρ (genericMap K K) = pullback.fst π (genericMap K K) ≫ f) :
    f.QuasiFiniteAt (genericPoint X) := by
  let t : Spec (CommRingCat.of K) := IsLocalRing.closedPoint K
  have ht : π (genericPoint X) = genericMap K K t := by
    exact (flat_map_generic π).trans ((genericPoint_eq_bot_of_affine (CommRingCat.of (𝓞 K))).trans
      (genericMap_apply t).symm)
  obtain ⟨x, hx, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := π) (g := genericMap K K)
    (genericPoint X) t ht
  have hz : pullback.fst ρ (genericMap K K) (fK x) = genericPoint Z := by
    rw [← Scheme.Hom.comp_apply, hK, Scheme.Hom.comp_apply, hx, map_generic]
  have := genericMap_isPreimmersion K
  have := generic_stalk_iso _ hx
  have := generic_stalk_iso _ hz
  have hq : (pullback.fst π (genericMap K K) ≫ f).QuasiFiniteAt x := by
    rw [← hK, Scheme.Hom.QuasiFiniteAt, Scheme.Hom.stalkMap_comp]
    exact (RingHom.QuasiFinite.respectsIso.cancel_left_isIso
      ((pullback.fst ρ (genericMap K K)).stalkMap (fK x)) (fK.stalkMap x)).mpr (fK.quasiFiniteAt x)
  rw [Scheme.Hom.QuasiFiniteAt, Scheme.Hom.stalkMap_comp] at hq
  rw [← hx]
  exact (RingHom.QuasiFinite.respectsIso.cancel_right_isIso (f.stalkMap _)
    ((pullback.fst π (genericMap K K)).stalkMap x)).mp hq

/-- Étaleness on a neighborhood in the integer model. Neither properness nor
normalization is needed, and finiteness is only used on the generic fiber. -/
theorem exists_etale_open (π : X ⟶ Base K) (ρ : Z ⟶ Base K)
    [Flat π] [Flat ρ] [LocallyOfFiniteType π] [LocallyOfFiniteType ρ]
    (f : X ⟶ Z) [IsDominant f] (hf : f ≫ ρ = π)
    (fK : pullback π (genericMap K K) ⟶ pullback ρ (genericMap K K)) [LocallyQuasiFinite fK]
    (hK : fK ≫ pullback.fst ρ (genericMap K K) = pullback.fst π (genericMap K K) ≫ f) :
    ∃ U : X.Opens, genericPoint X ∈ U ∧ Etale (U.ι ≫ f) := by
  have := charZero_functionField ρ
  have := LocallyOfFiniteType.isLocallyNoetherian ρ
  have : LocallyOfFiniteType (f ≫ ρ) := by rw [hf]; infer_instance
  have := locallyOfFiniteType_of_comp f ρ
  exact exists_etale_open_of_quasiFiniteAt f (quasiFiniteAt_generic π ρ f fK hK)

end Arithmetic

/-- Compose two maps étale near the successive points. -/
lemma etale_open_comp (f : X ⟶ Y) (g : Y ⟶ Z) {x : X}
    (hf : ∃ U : X.Opens, x ∈ U ∧ Etale (U.ι ≫ f))
    (hg : ∃ V : Y.Opens, f x ∈ V ∧ Etale (V.ι ≫ g)) :
    ∃ W : X.Opens, x ∈ W ∧ Etale (W.ι ≫ f ≫ g) := by
  obtain ⟨U, hx, hU⟩ := hf
  obtain ⟨V, hy, hV⟩ := hg
  let W := U ⊓ f ⁻¹ᵁ V
  have e : W ≤ f ⁻¹ᵁ V := inf_le_right
  have : Etale (f.resLE V W e ≫ V.ι) := by
    rw [f.resLE_comp_ι e, ← Scheme.homOfLE_ι_assoc X (show W ≤ U from inf_le_left)]
    infer_instance
  have := Etale.of_comp (f.resLE V W e) V.ι
  refine ⟨W, ⟨hx, hy⟩, ?_⟩
  rw [← f.resLE_comp_ι_assoc e]
  infer_instance

/-- Each power is étale on some neighborhood of a fixed point. The open may
shrink with the exponent. -/
lemma etale_open_pow (f : X ⟶ X) {x : X} (hfix : f x = x)
    (hf : ∃ U : X.Opens, x ∈ U ∧ Etale (U.ι ≫ f)) (n : ℕ) :
    ∃ W : X.Opens, x ∈ W ∧ Etale (W.ι ≫ End.of f ^ n) := by
  induction n with
  | zero =>
    refine ⟨⊤, trivial, ?_⟩
    rw [pow_zero, End.one_def, Category.comp_id]
    infer_instance
  | succ n ih =>
    rw [pow_succ, End.mul_def]
    exact etale_open_comp f (End.of f ^ n) hf (by rwa [hfix])

#print axioms exists_smooth_open
#print axioms exists_etale_open
#print axioms etale_open_comp
#print axioms etale_open_pow
end TorsionFields.Geometry.SliceOpen
