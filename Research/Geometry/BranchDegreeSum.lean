import Research.Geometry.BranchDegreeSumFiber
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-! Conservation of the degree at a reduced flat fiber, in particular over a DVR. -/
noncomputable section
namespace TorsionFields.Geometry.VerticalBranch
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing CoprimeLifting

variable {X Y Z : Scheme.{0}}

private lemma flat_fromSpecStalk (X : Scheme.{0}) (x : X) : Flat (X.fromSpecStalk x) := by
  obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ (⊤ : X.Opens) from trivial)
  rw [← hU.fromSpecStalk_eq_fromSpecStalk hx, IsAffineOpen.fromSpecStalk]
  have : Flat (Spec.map (X.presheaf.germ U x hx)) := by
    rw [Flat.SpecMap_iff]
    let := (X.presheaf.germ U x hx).hom.toAlgebra
    have := hU.isLocalization_stalk ⟨x, hx⟩
    exact IsLocalization.flat (X.presheaf.stalk x) (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
  infer_instance

private lemma flat_cancel_mono (g : X ⟶ Y) (i : Y ⟶ Z) [Mono i] (h : Flat (g ≫ i)) :
    Flat g :=
  MorphismProperty.of_isPullback (P := @Flat)
    (IsPullback.of_horiz_isIso_mono (fst := 𝟙 X) (g := i) ⟨Category.id_comp _⟩) h

private lemma flat_stalkMap_of_specialization (g : X ⟶ Y) {x z : X} (hx : x ⤳ z)
    (hz : Flat (X.fromSpecStalk z ≫ g)) : (g.stalkMap x).hom.Flat := by
  have : Flat (Spec.map (X.presheaf.stalkSpecializes hx)) := by
    apply flat_cancel_mono _ (X.fromSpecStalk z)
    rw [Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
    exact flat_fromSpecStalk _ _
  rw [← Flat.SpecMap_iff]
  apply flat_cancel_mono _ (Y.fromSpecStalk (g x))
  rw [Scheme.SpecMap_stalkMap_fromSpecStalk, ← Scheme.SpecMap_stalkSpecializes_fromSpecStalk hx,
    Category.assoc]
  infer_instance

/-- Flatness on stalks over `y` suffices after base change to the local scheme:
closedness gives a specialization above the closed point from every point. -/
lemma flat_pullback_fromSpecStalk (f : X ⟶ Y) [IsFinite f] (y : Y)
    (h : ∀ x : X, f x = y → (f.stalkMap x).hom.Flat) :
    Flat (pullback.snd f (Y.fromSpecStalk y)) := by
  let p := pullback.fst f (Y.fromSpecStalk y)
  let g := pullback.snd f (Y.fromSpecStalk y)
  have sq : p ≫ f = g ≫ Y.fromSpecStalk y := pullback.condition
  apply Flat.of_stalkMap
  intro t
  obtain ⟨z, htz, hz⟩ := g.isClosedMap.specializingMap (a := t) (specializes_closedPoint (g t))
  have hp : f (p z) = y := by
    rw [← Scheme.Hom.comp_apply, sq, Scheme.Hom.comp_apply, hz, Scheme.fromSpecStalk_closedPoint]
  have := flat_fromSpecStalk Y y
  have : Flat (Spec.map (p.stalkMap z)) := Flat.SpecMap_iff.mpr (Flat.stalkMap p z)
  have : Flat (Spec.map (f.stalkMap (p z))) := Flat.SpecMap_iff.mpr (h _ hp)
  have := flat_fromSpecStalk Y (f (p z))
  apply flat_stalkMap_of_specialization g htz
  apply flat_cancel_mono _ (Y.fromSpecStalk y)
  rw [Category.assoc, ← sq, ← Category.assoc, ← Scheme.SpecMap_stalkMap_fromSpecStalk,
    Category.assoc, ← Scheme.SpecMap_stalkMap_fromSpecStalk]
  infer_instance

variable [IsIntegral Y]

private lemma fiber_rank_at_generalization (f : X ⟶ Y) [IsFinite f] (y : Y)
    [IsNoetherianRing (Y.presheaf.stalk y)] [Flat (pullback.snd f (Y.fromSpecStalk y))]
    {z : Y} (h : z ⤳ y) (s : Spec (Y.residueField z)) :
    (f.fiberToSpecResidueField z).finrank s =
      (pullback.snd f (Y.fromSpecStalk y)).finrank (closedPoint (Y.presheaf.stalk y)) := by
  let i := Spec.map (Y.residue z) ≫ Spec.map (Y.presheaf.stalkSpecializes h)
  have hi : i ≫ Y.fromSpecStalk y = Y.fromSpecResidueField z := by
    unfold i
    rw [Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
    rfl
  have sq : IsPullback (f.fiberι z) (f.fiberToSpecResidueField z) f (i ≫ Y.fromSpecStalk y) := by
    rw [hi]
    exact IsPullback.of_hasPullback _ _
  have p := sq.of_right' (IsPullback.of_hasPullback f (Y.fromSpecStalk y))
  exact (Scheme.Hom.finrank_of_isPullback _ _ _ _ p s).trans
    ((pullback.snd f (Y.fromSpecStalk y)).isLocallyConstant_finrank.apply_eq_of_preconnectedSpace _ _)

private lemma degree_generic_residue (y : Y) (hy : y = genericPoint Y) :
    fieldDegree (Y.presheaf.stalkSpecializes (Specializes.of_eq hy) ≫ Y.residue y).hom = 1 := by
  subst y
  rw [TopCat.Presheaf.stalkSpecializes_refl, Category.id_comp]
  let := (Y.residue (genericPoint Y)).hom.toAlgebra
  apply Module.finrank_of_bijective_algebraMap
  exact ⟨(Y.residue (genericPoint Y)).hom.injective, Y.residue_surjective _⟩

variable [IsIntegral X]

lemma residueDegree_generic (f : X ⟶ Y) [IsDominant f] :
    f.residueDegree (genericPoint X) = degree f := by
  let i := Y.presheaf.stalkSpecializes (Specializes.of_eq (map_generic f)) ≫
    Y.residue (f (genericPoint X))
  have he : i ≫ f.residueFieldMap (genericPoint X) =
      functionFieldHom f ≫ X.residue (genericPoint X) := by
    unfold i
    rw [Category.assoc, Scheme.residue_residueFieldMap, functionFieldHom, Category.assoc]
  have hi : fieldDegree i.hom = 1 := degree_generic_residue _ (map_generic f)
  have hj : fieldDegree (X.residue (genericPoint X)).hom = 1 := by
    simpa only [TopCat.Presheaf.stalkSpecializes_refl, Category.id_comp] using
      degree_generic_residue (genericPoint X) rfl
  have h := congrArg (fun g : Y.functionField ⟶ X.residueField (genericPoint X) ↦
    fieldDegree g.hom) he
  rw [CommRingCat.hom_comp i, CommRingCat.hom_comp (functionFieldHom f),
    fieldDegree_comp, fieldDegree_comp, hi, hj, one_mul, mul_one] at h
  exact h

private lemma generic_fiber_finrank (f : X ⟶ Y) [IsFinite f] [IsDominant f]
    (s : Spec (Y.residueField (genericPoint Y))) :
    (f.fiberToSpecResidueField (genericPoint Y)).finrank s = degree f := by
  have unique (x : X) (hx : f x = genericPoint Y) : x = genericPoint X :=
    ((f.isDiscrete_preimage_singleton _).eq_of_specializes
      ((genericPoint_spec X).specializes trivial) (map_generic f) hx).symm
  have : AlgebraicGeometry.IsReduced (f.fiber (genericPoint Y)) := by
    apply isReduced_fiber_of_clear
    intro x hx
    rw [unique x hx]
    apply le_antisymm (map_maximalIdeal_le _)
    rw [show maximalIdeal (X.presheaf.stalk (genericPoint X)) = ⊥ from
      isField_iff_maximalIdeal_eq.mp (Field.toIsField X.functionField)]
    exact bot_le
  classical
  have he : (f.finite_preimage_singleton (genericPoint Y)).toFinset = {genericPoint X} := by
    rw [Finset.eq_singleton_iff_unique_mem]
    simp only [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨map_generic f, unique⟩
  rw [← sum_residueDegree_eq_fiber_finrank, he, Finset.sum_singleton, residueDegree_generic]

/-- A finite dominant map has degree equal to the sum of residue degrees over
a reduced fiber if it is flat at every point of that fiber. -/
theorem sum_residueDegree_of_flat (f : X ⟶ Y) [IsFinite f] [IsDominant f] (y : Y)
    [IsNoetherianRing (Y.presheaf.stalk y)] [AlgebraicGeometry.IsReduced (f.fiber y)]
    (hf : ∀ x : X, f x = y → (f.stalkMap x).hom.Flat) :
    ∑ x ∈ (f.finite_preimage_singleton y).toFinset, f.residueDegree x = degree f := by
  have := flat_pullback_fromSpecStalk f y hf
  rw [sum_residueDegree_eq_fiber_finrank f y default,
    fiber_rank_at_generalization f y (Specializes.of_eq rfl),
    ← fiber_rank_at_generalization f y ((genericPoint_spec Y).specializes trivial) default,
    generic_fiber_finrank]

private lemma injective_stalk_of_dominant (f : X ⟶ Y) [IsDominant f] (x : X) :
    Function.Injective (f.stalkMap x).hom := by
  have hx : genericPoint X ⤳ x := (genericPoint_spec X).specializes trivial
  have hy : genericPoint Y ⤳ f x := (genericPoint_spec Y).specializes trivial
  have he : f.stalkMap x ≫ X.presheaf.stalkSpecializes hx =
      Y.presheaf.stalkSpecializes hy ≫ functionFieldHom f := by
    rw [← Scheme.Hom.stalkSpecializes_stalkMap, functionFieldHom,
      TopCat.Presheaf.stalkSpecializes_comp_assoc]
  have hi : Function.Injective (f.stalkMap x ≫ X.presheaf.stalkSpecializes hx).hom := by
    rw [he]
    exact (functionFieldHom f).hom.injective.comp (IsFractionRing.injective _ Y.functionField)
  exact Function.Injective.of_comp (f := (X.presheaf.stalkSpecializes hx).hom) hi

lemma flat_stalk_of_dvr (f : X ⟶ Y) [IsDominant f] (x : X)
    [IsDiscreteValuationRing (Y.presheaf.stalk (f x))] : (f.stalkMap x).hom.Flat := by
  let := (f.stalkMap x).hom.toAlgebra
  have : Module.IsTorsionFree (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (injective_stalk_of_dominant f x)
  exact inferInstanceAs (Module.Flat (Y.presheaf.stalk (f x)) (X.presheaf.stalk x))

/-- The unramified degree formula over a DVR. Neither normality upstairs nor
separability of any of the residue fields is required. -/
theorem sum_residueDegree_of_clear (f : X ⟶ Y) [IsFinite f] [IsDominant f] (y : Y)
    [IsDiscreteValuationRing (Y.presheaf.stalk y)] (hc : ∀ x : X, f x = y → Clear f x) :
    ∑ x ∈ (f.finite_preimage_singleton y).toFinset, f.residueDegree x = degree f := by
  have := isReduced_fiber_of_clear f y hc
  apply sum_residueDegree_of_flat
  intro x hx
  subst y
  exact flat_stalk_of_dvr f x

#print axioms sum_residueDegree_of_flat
#print axioms sum_residueDegree_of_clear
end TorsionFields.Geometry.VerticalBranch
