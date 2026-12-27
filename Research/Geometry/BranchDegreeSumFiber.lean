import Research.Geometry.VerticalBranch
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.Morphisms.FlatRank

/-! Residue degrees and the rank of the reduced scheme-theoretic fiber. -/
noncomputable section
namespace TorsionFields.Geometry.VerticalBranch
open AlgebraicGeometry CategoryTheory IsLocalRing CoprimeLifting

variable {X Y : Scheme.{0}}

lemma residueDegree_pos (f : X ⟶ Y) [IsFinite f] (x : X) : 0 < f.residueDegree x := by
  have : IsClosedImmersion (f.asFiberHom x) :=
    .of_isPreimmersion _ (by rw [f.range_asFiberHom]; exact isClosed_singleton)
  have hf : (f.residueFieldMap x).hom.Finite := by
    rw [← IsFinite.SpecMap_iff, ← f.asFiberHom_fiberToSpecResidueField]
    infer_instance
  let := (f.residueFieldMap x).hom.toAlgebra
  have : Module.Finite (Y.residueField (f x)) (X.residueField x) := hf
  exact Module.finrank_pos

lemma residueDegree_surjectiveOnStalks (f : X ⟶ Y) [SurjectiveOnStalks f] (x : X) :
    f.residueDegree x = 1 := by
  let := (f.residueFieldMap x).hom.toAlgebra
  apply Module.finrank_of_bijective_algebraMap
  refine ⟨(f.residueFieldMap x).hom.injective, fun a ↦ ?_⟩
  obtain ⟨b, rfl⟩ := X.residue_surjective x a
  obtain ⟨c, rfl⟩ := f.stalkMap_surjective x b
  exact ⟨Y.residue (f x) c, ConcreteCategory.congr_hom (Scheme.residue_residueFieldMap f x) c⟩

lemma residueDegree_fiber (f : X ⟶ Y) (y : Y) (t : f.fiber y) :
    (f.fiberToSpecResidueField y).residueDegree t = f.residueDegree (f.fiberι y t) := by
  have h := congrArg (fun g : f.fiber y ⟶ Y ↦ g.residueDegree t) (f.fiber_fac y)
  rw [residueDegree_comp, residueDegree_comp, residueDegree_surjectiveOnStalks (f.fiberι y),
    residueDegree_surjectiveOnStalks (Y.fromSpecResidueField y), mul_one, one_mul] at h
  exact h.symm

section Fields
variable {K L : Type} [Field K] [Field L]

private def fieldPointMap (K : Type) [Field K] (x : Spec (CommRingCat.of K)) :
    CommRingCat.of K ⟶ (Spec (CommRingCat.of K)).residueField x :=
  StructureSheaf.toStalk K x ≫ (Spec (CommRingCat.of K)).residue x

set_option backward.isDefEq.respectTransparency false in
private lemma spec_fieldPointMap (x : Spec (CommRingCat.of K)) :
    Spec.map (fieldPointMap K x) = (Spec (CommRingCat.of K)).fromSpecResidueField x := by
  rw [fieldPointMap, Spec.map_comp, Scheme.fromSpecResidueField, Spec.fromSpecStalk_eq']

set_option backward.isDefEq.respectTransparency false in
private lemma degree_fieldPointMap (x : Spec (CommRingCat.of K)) :
    fieldDegree (fieldPointMap K x).hom = 1 := by
  let := (fieldPointMap K x).hom.toAlgebra
  apply Module.finrank_of_bijective_algebraMap
  refine ⟨(fieldPointMap K x).hom.injective,
    ((Spec (CommRingCat.of K)).residue_surjective x).comp ?_⟩
  change Function.Surjective (StructureSheaf.toStalk K x)
  erw [Subsingleton.elim x (closedPoint K), ← stalkClosedPointIso_inv (CommRingCat.of K)]
  exact (ConcreteCategory.bijective_of_isIso _).surjective

lemma residueDegree_spec_fields (i : CommRingCat.of K ⟶ CommRingCat.of L)
    (x : Spec (CommRingCat.of L)) :
    (Spec.map i).residueDegree x = fieldDegree i.hom := by
  have h : fieldPointMap K (Spec.map i x) ≫ (Spec.map i).residueFieldMap x =
      i ≫ fieldPointMap L x := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp, spec_fieldPointMap, spec_fieldPointMap,
      Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
  have hd := congrArg (fun g : CommRingCat.of K ⟶ (Spec (CommRingCat.of L)).residueField x ↦
    fieldDegree g.hom) h
  rw [CommRingCat.hom_comp, CommRingCat.hom_comp, fieldDegree_comp, fieldDegree_comp,
    degree_fieldPointMap, degree_fieldPointMap, one_mul, mul_one] at hd
  exact hd

private lemma residueDegree_quotient {B : Type} [CommRing B] [Algebra K B]
    (m : MaximalSpectrum B) :
    (Spec.map (CommRingCat.ofHom (algebraMap K B))).residueDegree
      (⟨m.asIdeal, m.isMaximal.isPrime⟩ : PrimeSpectrum B) = Module.finrank K (B ⧸ m.asIdeal) := by
  let : Field (B ⧸ m.asIdeal) := Ideal.Quotient.field _
  let q := CommRingCat.ofHom (Ideal.Quotient.mk m.asIdeal)
  let i := CommRingCat.ofHom (algebraMap K B)
  let x : Spec (CommRingCat.of (B ⧸ m.asIdeal)) := closedPoint (B ⧸ m.asIdeal)
  have : IsClosedImmersion (Spec.map q) :=
    .spec_of_surjective q Ideal.Quotient.mk_surjective
  have hx : Spec.map q x = (⟨m.asIdeal, m.isMaximal.isPrime⟩ : PrimeSpectrum B) := by
    apply PrimeSpectrum.ext
    change Ideal.comap (Ideal.Quotient.mk m.asIdeal) (maximalIdeal (B ⧸ m.asIdeal)) = m.asIdeal
    rw [maximalIdeal_eq_bot, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
  have h := residueDegree_spec_fields (i ≫ q) x
  rw [Spec.map_comp, residueDegree_comp, residueDegree_surjectiveOnStalks (Spec.map q),
    mul_one, hx] at h
  change _ = fieldDegree (algebraMap K (B ⧸ m.asIdeal)) at h
  unfold fieldDegree at h
  erw [toAlgebra_algebraMap] at h
  exact h

private lemma sum_spec (B : Type) [CommRing B] [Algebra K B] [Module.Finite K B]
    [_root_.IsReduced B] [Fintype (PrimeSpectrum B)] (s : Spec (CommRingCat.of K)) :
    let g := Spec.map (CommRingCat.ofHom (algebraMap K B))
    ∑ t : PrimeSpectrum B, g.residueDegree t = g.finrank s := by
  have : IsArtinianRing B := .of_finite K B
  let := Fintype.ofFinite (MaximalSpectrum B)
  let e := (IsArtinianRing.equivPi B).restrictScalars K
  dsimp only
  rw [Scheme.Hom.finrank_SpecMap_algebraMap K B s, Module.rankAtStalk_eq_finrank_of_free]
  change _ = Module.finrank K B
  rw [e.toLinearEquiv.finrank_eq, Module.finrank_pi_fintype]
  exact Fintype.sum_equiv IsArtinianRing.primeSpectrumEquivMaximalSpectrum _ _
    fun x ↦ residueDegree_quotient (K := K) (B := B) ⟨x.asIdeal, inferInstance⟩

/-- On a finite reduced scheme over a field the rank is the sum of the actual
residue degrees, with no geometric splitting or separability assumption. -/
lemma sum_residueDegree_over_field (g : X ⟶ Spec (CommRingCat.of K)) [IsFinite g]
    [AlgebraicGeometry.IsReduced X] [Fintype X] (s : Spec (CommRingCat.of K)) :
    ∑ t : X, g.residueDegree t = g.finrank s := by
  have : IsAffine X := isAffine_of_isAffineHom g
  let : Fintype (PrimeSpectrum Γ(X, ⊤)) := Fintype.ofEquiv X (Scheme.homeoOfIso X.isoSpec).toEquiv
  rw [← Scheme.Hom.finrank_comp_left_of_isIso X.isoSpec.inv g]
  trans ∑ t : PrimeSpectrum Γ(X, ⊤), (X.isoSpec.inv ≫ g).residueDegree t
  · symm
    let e : PrimeSpectrum Γ(X, ⊤) ≃ X := (Scheme.homeoOfIso X.isoSpec.symm).toEquiv
    apply Fintype.sum_equiv e
    intro t
    rw [residueDegree_comp X.isoSpec.inv g t, residueDegree_surjectiveOnStalks X.isoSpec.inv t,
      mul_one]
    rfl
  obtain ⟨i, hi⟩ := Spec.map_surjective (X.isoSpec.inv ≫ g)
  have hfin : i.hom.Finite := (IsFinite.SpecMap_iff i).mp (by rw [hi]; infer_instance)
  let := i.hom.toAlgebra
  have : Module.Finite K Γ(X, ⊤) := hfin
  rw [← hi]
  exact sum_spec Γ(X, ⊤) s

end Fields

lemma sum_residueDegree_eq_fiber_finrank (f : X ⟶ Y) [IsFinite f] (y : Y)
    [AlgebraicGeometry.IsReduced (f.fiber y)] (s : Spec (Y.residueField y)) :
    ∑ x ∈ (f.finite_preimage_singleton y).toFinset, f.residueDegree x =
      (f.fiberToSpecResidueField y).finrank s := by
  let := Fintype.ofFinite (f.fiber y)
  rw [← sum_residueDegree_over_field (K := Y.residueField y)]
  symm
  apply Finset.sum_bij (fun t _ ↦ f.fiberι y t)
  · intro t _
    rw [Set.Finite.mem_toFinset, ← f.range_fiberι]
    exact Set.mem_range_self t
  · exact fun _ _ _ _ h ↦ (f.fiberι y).isEmbedding.injective h
  · intro x hx
    rw [Set.Finite.mem_toFinset, ← f.range_fiberι] at hx
    obtain ⟨t, rfl⟩ := hx
    exact ⟨t, Finset.mem_univ _, rfl⟩
  · exact fun t _ ↦ residueDegree_fiber f y t

private lemma isField_stalk_spec_field (K : Type) [Field K] (x : Spec (CommRingCat.of K)) :
    IsField ((Spec (CommRingCat.of K)).presheaf.stalk x) := by
  rw [Subsingleton.elim x (closedPoint K)]
  exact (stalkClosedPointIso (CommRingCat.of K)).commRingCatIsoToRingEquiv.isField
    (Field.toIsField K)

private lemma image_maximalIdeal_through_field {Z : Scheme.{0}} (g : X ⟶ Y) (h : Y ⟶ Z)
    [SurjectiveOnStalks h] (x : X) (hy : IsField (Y.presheaf.stalk (g x))) :
    (maximalIdeal (Z.presheaf.stalk ((g ≫ h) x))).map ((g ≫ h).stalkMap x).hom = ⊥ := by
  have he := (map_maximalIdeal_of_surjective (h.stalkMap (g x)).hom
    (h.stalkMap_surjective (g x))).trans (isField_iff_maximalIdeal_eq.mp hy)
  rw [Scheme.Hom.stalkMap_comp]
  exact (Ideal.map_map (h.stalkMap (g x)).hom (g.stalkMap x).hom).symm.trans
    ((congrArg (Ideal.map (g.stalkMap x).hom) he).trans Ideal.map_bot)

/-- Equality of the extended maximal ideal with the upstairs maximal ideal
forces the fiber stalk to be a field. -/
lemma isReduced_fiber_of_clear (f : X ⟶ Y) (y : Y) (hc : ∀ x : X, f x = y → Clear f x) :
    AlgebraicGeometry.IsReduced (f.fiber y) := by
  apply +allowSynthFailures isReduced_of_isReduced_stalk
  intro t
  have h := hc (f.fiberι y t) (f.fiberHomeo y t).2
  unfold Clear at h
  have hm : maximalIdeal ((f.fiber y).presheaf.stalk t) = ⊥ := by
    rw [← map_maximalIdeal_of_surjective ((f.fiberι y).stalkMap t).hom
      ((f.fiberι y).stalkMap_surjective t), ← h,
      Ideal.map_map, ← CommRingCat.hom_comp, ← Scheme.Hom.stalkMap_comp]
    let image (e : f.fiber y ⟶ Y) :=
      (maximalIdeal (Y.presheaf.stalk (e t))).map (e.stalkMap t).hom
    change image (f.fiberι y ≫ f) = ⊥
    rw [f.fiber_fac]
    exact image_maximalIdeal_through_field _ _ t (isField_stalk_spec_field (Y.residueField y) _)
  let := (isField_iff_maximalIdeal_eq.mpr hm).toField
  infer_instance

#print axioms residueDegree_pos
#print axioms sum_residueDegree_eq_fiber_finrank
#print axioms isReduced_fiber_of_clear
end TorsionFields.Geometry.VerticalBranch
