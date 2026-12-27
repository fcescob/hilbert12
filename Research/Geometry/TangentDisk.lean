import Research.Geometry.Tangent
import Research.Geometry.SchemeJets

/-! Passage from a geometric eigenvector to a tangent functional on the
uncompleted local ring of the special point of a section. -/
noncomputable section
namespace TorsionFields.Geometry
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing TrivSqZeroExt
open ReturnComparison
open scoped TorsionFields.Geometry.Dual

variable {K D F : Type} [Field K] [NumberField K] [Field D] [Field F]
  {O : Type} [CommRing O] {X : Scheme.{0}}

namespace Disk

/-- An injective local hom induces an epimorphism even when the rings
are not reduced: compare the maps on the stalk at the common closed image. -/
lemma epi_sp_of_injective {A B : Type} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] (i : A →+* B) [IsLocalHom i]
    (hi : Function.Injective i) : Epi (sp i) where
  left_cancellation {Y} P Q h := by
    have hPQ : Q (closedPoint A) = P (closedPoint A) := by
      have he := congrArg (fun f : Spec (CommRingCat.of B) ⟶ Y => f (closedPoint B)) h.symm
      change Q (sp i _) = P (sp i _) at he
      rwa [show sp i (closedPoint B) = closedPoint A from comap_closedPoint i] at he
    have hP : P (closedPoint A) = P (closedPoint A) := rfl
    have he : sectionEval P _ hP = sectionEval Q _ hPQ := by
      apply (RingHom.cancel_left hi).mp
      apply sp_inj
      rw [← cancel_mono (Y.fromSpecStalk _), sp_comp, sp_comp, Category.assoc, Category.assoc,
        sp_sectionEval, sp_sectionEval, h]
    rw [← sp_sectionEval hP, ← sp_sectionEval hPQ, he]

end Disk

lemma Dual.epi_change (e : D →+* F) {c : F} (hc : c ≠ 0) : Epi (sp (Dual.change e c)) := by
  have : IsLocalHom (Dual.change e c) := by
    constructor
    intro x hx
    rw [isUnit_iff_isUnit_fst, Dual.change_fst] at hx
    exact isUnit_iff_isUnit_fst.mpr (isUnit_of_map_unit e _ hx)
  exact Disk.epi_sp_of_injective _ (Dual.change_injective e hc)

/-- Extend the values without enlarging the monoid of return ideals. -/
def IdealCharacter.map (χ : IdealCharacter K D) (e : D →+* F) : IdealCharacter K F where
  domain := χ.domain
  value a := Units.map e.toMonoidHom (χ.value a)
  mul a ha b hb := by rw [χ.mul a ha b hb, map_mul]

variable [Algebra K D] {Y : Model K} {P : Y.Pt D} {χ : IdealCharacter K D}

namespace Model.Vector
variable (V : Y.Vector P) (e : D →+* F)

/-- Extension along a field homomorphism, with no choice of `K`-algebra on `F`. -/
def extendMap : Spec (CommRingCat.of (DualNumber F)) ⟶ Y.X :=
  sp (Dual.change e 1) ≫ V.map

lemma extendMap_atPoint : sp (Dual.reduce F) ≫ V.extendMap e = sp e ≫ P.val := by
  rw [extendMap, ← Category.assoc, ← sp_comp, Dual.change_reduce, sp_comp,
    Category.assoc, V.atPoint]

lemma extendMap_over : V.extendMap e ≫ Y.π = sp (Dual.base F) ≫ sp e ≫ genericMap K D := by
  rw [extendMap, Category.assoc, V.over, ← Category.assoc, ← sp_comp, Dual.change_base,
    sp_comp, Category.assoc]

lemma extendMap_nonzero (h : V.Nonzero) : V.extendMap e ≠ sp (Dual.base F) ≫ sp e ≫ P.val := by
  have := Dual.epi_change e (one_ne_zero : (1 : F) ≠ 0)
  intro he
  apply h
  rw [← cancel_epi (sp (Dual.change e 1)), ← Category.assoc (sp (Dual.change e 1)),
    ← sp_comp, Dual.change_base, sp_comp, Category.assoc]
  exact he

lemma extendMap_eigen (h : V.Eigen χ) (a : Id K) (ha : a ∈ χ.domain) :
    V.extendMap e ≫ Y.ψ a = sp (Dual.change (RingHom.id F) (e (χ.value a))) ≫ V.extendMap e := by
  rw [extendMap, Category.assoc, h a ha, ← Category.assoc, ← Category.assoc, ← sp_comp,
    ← sp_comp, Dual.change_comp, Dual.change_comp, RingHom.id_comp, RingHom.comp_id, one_mul,
    map_one, mul_one]

/-- The extension is again a vector at the changed point for a `K`-embedding. -/
def extend [Algebra K F] (i : D →ₐ[K] F) : Y.Vector (Y.change i P) where
  map := V.extendMap i.toRingHom
  atPoint := V.extendMap_atPoint i.toRingHom
  «over» := by
    rw [extendMap_over, ← P.property, ← Category.assoc (sp i.toRingHom)]
    exact congrArg (sp (Dual.base F) ≫ ·) (Y.change i P).property

lemma Nonzero.extend [Algebra K F] (i : D →ₐ[K] F) (h : V.Nonzero) : (V.extend i).Nonzero :=
  V.extendMap_nonzero i.toRingHom h

lemma Eigen.extend [Algebra K F] (i : D →ₐ[K] F) (h : V.Eigen χ) :
    (V.extend i).Eigen (χ.map i.toRingHom) := V.extendMap_eigen i.toRingHom h

end Model.Vector

namespace Disk
variable [IsLocalRing O] [Algebra O F] {z : Spec (CommRingCat.of O) ⟶ X} {y : X}
  {π : X ⟶ Spec (CommRingCat.of O)} {T : Spec (CommRingCat.of (DualNumber F)) ⟶ X}

/-- A tangent at the generic section has closed image generalizing the reduction. -/
lemma tangent_specializes (hT : sp (Dual.reduce F) ≫ T = sp (algebraMap O F) ≫ z)
    (hy : z (closedPoint O) = y) : T (closedPoint (DualNumber F)) ⤳ y := by
  have he := congrArg (fun f : Spec (CommRingCat.of F) ⟶ X => f (closedPoint F)) hT
  change T (sp (Dual.reduce F) _) = z (sp (algebraMap O F) _) at he
  rw [show sp (Dual.reduce F) (closedPoint F) = closedPoint (DualNumber F) from
    comap_closedPoint (Dual.reduce F)] at he
  rw [he, ← hy]
  exact (specializes_closedPoint _).map z.continuous

/-- Restrict germs at the special point to the generic tangent, by generization. -/
def tangentEval (hT : sp (Dual.reduce F) ≫ T = sp (algebraMap O F) ≫ z)
    (hy : z (closedPoint O) = y) : X.presheaf.stalk y →+* DualNumber F :=
  (X.presheaf.stalkSpecializes (tangent_specializes hT hy) ≫ Scheme.stalkClosedPointTo T).hom

variable (hT : sp (Dual.reduce F) ≫ T = sp (algebraMap O F) ≫ z) (hy : z (closedPoint O) = y)

lemma sp_tangentEval : sp (tangentEval hT hy) ≫ X.fromSpecStalk y = T := by
  rw [tangentEval, sp, CommRingCat.ofHom_hom, Spec.map_comp, Category.assoc,
    Scheme.SpecMap_stalkSpecializes_fromSpecStalk, Scheme.Spec_stalkClosedPointTo_fromSpecStalk]

lemma tangentEval_reduce : (Dual.reduce F).comp (tangentEval hT hy) =
    (algebraMap O F).comp (sectionEval z y hy) := by
  apply sp_inj
  rw [← cancel_mono (X.fromSpecStalk y), sp_comp, sp_comp, Category.assoc, Category.assoc,
    sp_tangentEval, hT, sp_sectionEval]

lemma tangentEval_stalkBase (ho : T ≫ π = sp (Dual.base F) ≫ sp (algebraMap O F)) :
    (tangentEval hT hy).comp (stalkBase π y) = (Dual.base F).comp (algebraMap O F) := by
  apply sp_inj
  rw [sp_comp, sp_comp, sp_stalkBase, ← Category.assoc, sp_tangentEval, ho]

lemma tangentEval_nonzero (hn : T ≠ sp (Dual.base F) ≫ sp (Dual.reduce F) ≫ T) :
    ∃ a, (tangentEval hT hy a).snd ≠ 0 := by
  by_contra! h
  have he : tangentEval hT hy = (Dual.base F).comp ((Dual.reduce F).comp (tangentEval hT hy)) := by
    apply RingHom.ext
    intro a
    exact TrivSqZeroExt.ext rfl (h a)
  apply hn
  calc
    T = sp (tangentEval hT hy) ≫ X.fromSpecStalk y := (sp_tangentEval hT hy).symm
    _ = _ := by rw [he, sp_comp, sp_comp, Category.assoc, Category.assoc, sp_tangentEval]

lemma tangentEval_loop {U : X ⟶ X} (hU : U y = y) {c : F}
    (h : T ≫ U = sp (Dual.change (RingHom.id F) c) ≫ T) :
    (tangentEval hT hy).comp (loop U y hU) =
      (Dual.change (RingHom.id F) c).comp (tangentEval hT hy) := by
  apply sp_inj
  rw [← cancel_mono (X.fromSpecStalk y), sp_comp, sp_comp, Category.assoc, loop_fromSpecStalk,
    ← Category.assoc, sp_tangentEval, h, Category.assoc, sp_tangentEval]

end Disk

namespace Model.Vector
variable [Algebra O F] (V : Y.Vector P) (e : D →+* F) {g : Spec (CommRingCat.of O) ⟶ Base K}
  {j : X ⟶ pullback Y.π g} {z : Spec (CommRingCat.of O) ⟶ X}
  {T : Spec (CommRingCat.of (DualNumber F)) ⟶ X}

/-- The section and its generic point already imply compatibility over the base. -/
lemma exists_pullback_tangent {s : Spec (CommRingCat.of O) ⟶ pullback Y.π g}
    (hs : s ≫ pullback.snd Y.π g = 𝟙 _)
    (hP : sp (algebraMap O F) ≫ s ≫ pullback.fst Y.π g = sp e ≫ P.val) :
    ∃ T : Spec (CommRingCat.of (DualNumber F)) ⟶ pullback Y.π g,
      T ≫ pullback.fst Y.π g = V.extendMap e ∧
      T ≫ pullback.snd Y.π g = sp (Dual.base F) ≫ sp (algebraMap O F) ∧
      sp (Dual.reduce F) ≫ T = sp (algebraMap O F) ≫ s := by
  have h : V.extendMap e ≫ Y.π = (sp (Dual.base F) ≫ sp (algebraMap O F)) ≫ g := by
    rw [extendMap_over, ← P.property, ← Category.assoc (sp e), ← hP, Category.assoc,
      Category.assoc, pullback.condition, ← Category.assoc s, hs, Category.id_comp,
      Category.assoc]
  refine ⟨pullback.lift _ _ h, pullback.lift_fst .., pullback.lift_snd .., ?_⟩
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, extendMap_atPoint, Category.assoc, hP]
  · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, ← sp_comp, Dual.reduce_base,
      Category.assoc, hs, Category.comp_id]
    exact (congrArg (· ≫ sp (algebraMap O F)) (Spec.map_id _)).trans (Category.id_comp _)

lemma tangent_nonzero (hn : V.Nonzero) {q : X ⟶ Y.X} (hT : T ≫ q = V.extendMap e) :
    T ≠ sp (Dual.base F) ≫ sp (Dual.reduce F) ≫ T := by
  intro he
  apply V.extendMap_nonzero e hn
  have h := congrArg (· ≫ q) he
  rwa [Category.assoc, Category.assoc, hT, extendMap_atPoint] at h

lemma tangent_eigen [Mono j] (hχ : V.Eigen χ) (a : Id K) (ha : a ∈ χ.domain)
    (hT : T ≫ j ≫ pullback.fst Y.π g = V.extendMap e)
    (ho : T ≫ j ≫ pullback.snd Y.π g = sp (Dual.base F) ≫ sp (algebraMap O F))
    {U : X ⟶ X} (hU : U ≫ j = j ≫ Y.baseEnd g a) :
    T ≫ U = sp (Dual.change (RingHom.id F) (e (χ.value a))) ≫ T := by
  rw [← cancel_mono j, Category.assoc, hU]
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, Y.baseEnd_fst, ← Category.assoc j, ← Category.assoc,
      hT, V.extendMap_eigen e hχ a ha, Category.assoc, Category.assoc, hT]
  · rw [Category.assoc, Category.assoc, Y.baseEnd_snd, ho, Category.assoc, Category.assoc,
      ho, ← Category.assoc, ← sp_comp (Dual.base F), Dual.change_base, RingHom.comp_id]

lemma tangentEval_eigen [IsLocalRing O] [Mono j] (hχ : V.Eigen χ)
    (hT : T ≫ j ≫ pullback.fst Y.π g = V.extendMap e)
    (ho : T ≫ j ≫ pullback.snd Y.π g = sp (Dual.base F) ≫ sp (algebraMap O F))
    (ht : sp (Dual.reduce F) ≫ T = sp (algebraMap O F) ≫ z)
    {y : X} (hy : z (closedPoint O) = y) (a : Id K) (ha : a ∈ χ.domain)
    {U : X ⟶ X} (hU : U ≫ j = j ≫ Y.baseEnd g a) (hu : U y = y) :
    (Disk.tangentEval ht hy).comp (Disk.loop U y hu) =
      (Dual.change (RingHom.id F) (e (χ.value a))).comp (Disk.tangentEval ht hy) :=
  Disk.tangentEval_loop ht hy hu (V.tangent_eigen e hχ a ha hT ho hU)

end Model.Vector

#print axioms Model.Vector.Nonzero.extend
#print axioms Model.Vector.Eigen.extend
#print axioms Model.Vector.exists_pullback_tangent
#print axioms Disk.tangentEval_nonzero
#print axioms Model.Vector.tangentEval_eigen
end TorsionFields.Geometry
