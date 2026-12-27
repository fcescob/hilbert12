import Research.Geometry.Anchor
import Research.Geometry.UniformModelOpenBase

/-! Differentiating an ideal operator between two different field-valued points. -/
noncomputable section
namespace TorsionFields.Geometry
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing NumberField
open Disk ReturnComparison

namespace TangentMatrix
variable {R A B D : Type} [CommRing R] [CommRing A] [CommRing B] [Field D]
  {i : R →+* A} {j : R →+* B} {p : B →+* D} {q : A →+* D}
  (f : A →+* B) (hi : f.comp i = j) (hp : p.comp f = q)

/-- The differential is precomposition of derivations, also when the source
and target have different local rings. -/
def push : Space j p →ₗ[D] Space i q where
  toFun v := ⟨v.val ∘ f, fun x y => by simp only [Function.comp_apply, map_add, v.property.1],
    fun x y => by
      have he (z) : p (f z) = q z := RingHom.congr_fun hp z
      simp only [Function.comp_apply, map_mul, v.property.2.1, he],
    fun r => (congrArg v.val (RingHom.congr_fun hi r)).trans (v.property.2.2 r)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma dualHom_push (v : Space j p) : dualHom (push f hi hp v) = (dualHom v).comp f :=
  RingHom.ext fun x => TrivSqZeroExt.ext (RingHom.congr_fun hp.symm x) rfl

private lemma dual_nilpotent (D : Type) [Field D] : IsNilpotent (RingHom.ker (Dual.reduce D)) := by
  suffices h : RingHom.ker (Dual.reduce D) ^ 2 = ⊥ from ⟨2, h⟩
  rw [sq, eq_bot_iff, Ideal.mul_le]
  intro x hx y hy
  have hx0 : x.fst = 0 := hx
  have hy0 : y.fst = 0 := hy
  rw [Ideal.mem_bot]
  apply TrivSqZeroExt.ext <;> simp [hx0, hy0]

/-- Unique lifting of dual numbers along an étale map gives the tangent
isomorphism without any equidimensionality assumption on the ambient scheme. -/
theorem bijective_push (hf : f.FormallyEtale) : Function.Bijective (push f hi hp) := by
  let := f.toAlgebra
  have : Algebra.FormallyEtale A B := hf
  constructor
  · intro v w h
    have he : (dualHom v).comp f = (dualHom w).comp f := by
      rw [← dualHom_push f hi hp v, ← dualHom_push f hi hp w, h]
    let := ((dualHom v).comp f).toAlgebra
    let g : B →ₐ[A] DualNumber D := ⟨dualHom v, fun _ => rfl⟩
    let k : B →ₐ[A] DualNumber D := ⟨dualHom w, RingHom.congr_fun he.symm⟩
    have hg := Algebra.FormallyUnramified.ext' (Dual.reduce D) (dual_nilpotent D) g k (fun _ => rfl)
    exact dualHom_injective (congrArg AlgHom.toRingHom hg)
  · intro v
    let := (dualHom v).toAlgebra
    let := q.toAlgebra
    let r : DualNumber D →ₐ[A] D := ⟨Dual.reduce D, fun _ => rfl⟩
    let t : B →ₐ[A] D := ⟨p, RingHom.congr_fun hp⟩
    have hr : Function.Surjective r := fun d => ⟨Dual.base D d, rfl⟩
    let g := Algebra.FormallySmooth.liftOfSurjective t r hr (dual_nilpotent D)
    have hg : (Dual.reduce D).comp g.toRingHom = p :=
      RingHom.ext (Algebra.FormallySmooth.liftOfSurjective_apply t r hr (dual_nilpotent D))
    have hgf : g.toRingHom.comp f = dualHom v := g.comp_algebraMap
    have hb : g.toRingHom.comp j = (Dual.base D).comp (p.comp j) := by
      rw [← hi, ← RingHom.comp_assoc, hgf, ← RingHom.comp_assoc i f p, hp, dualHom_base]
    refine ⟨ofDual g.toRingHom hg hb, dualHom_injective ?_⟩
    rw [dualHom_push, dualHom_ofDual, hgf]

end TangentMatrix

namespace Model
open TangentMatrix
variable {K D : Type} [Field K] [NumberField K] [Field D] [Algebra K D]
  {Y : Model K} {U : Y.X.Opens}

/-- A point of the generic fiber sees the same local rings as the model.
Apply this at both ends of a generic étale arrow. -/
theorem GenericEtaleOn.formallyEtale_stalkMap (he : Y.GenericEtaleOn U) (a : Id K) {x : Y.X}
    (hx : Y.π x = (⊥ : PrimeSpectrum (𝓞 K))) (hP : x ∈ U) (ha : Y.ψ a x ∈ U) :
    ((Y.ψ a).stalkMap x).hom.FormallyEtale := by
  let := ((Y.ψ a).stalkMap x).hom.toAlgebra
  refine Algebra.FormallyEtale.iff_formallyUnramified_and_formallySmooth.mpr
    ⟨he.stalkMap a hx hP ha, ?_⟩
  change ((Y.ψ a).stalkMap x).hom.FormallySmooth
  let i := pullback.fst Y.π (genericMap K K)
  obtain ⟨t, rfl⟩ : x ∈ Set.range i := by rw [show i = _ from rfl, Y.range_fiberProjection]; exact hx
  have e : Y.geometricEnd K a ≫ i = i ≫ Y.ψ a := Y.baseEnd_fst _ _
  obtain ⟨V, ht, hV⟩ := he a t hP
    (show i (Y.geometricEnd K a t) ∈ U from
      (congrArg (fun m : Y.geometricFiber K ⟶ Y.X => m t) e).symm ▸ ha)
  let u := Y.geometricEnd K a
  let s : ↥(V.toScheme) := ⟨t, ht⟩
  have huv : ((V.ι ≫ u).stalkMap s).hom.FormallySmooth := by
    rw [← Scheme.Hom.mem_smoothLocus, Scheme.Hom.smoothLocus_eq_top]
    trivial
  rw [Scheme.Hom.stalkMap_comp] at huv
  have : IsIso (V.ι.stalkMap s) := (IsOpenImmersion.iff_isIso_stalkMap (f := V.ι)).mp inferInstance |>.2 s
  have hu : (u.stalkMap t).hom.FormallySmooth :=
    (RingHom.FormallySmooth.respectsIso.cancel_right_isIso (u.stalkMap (V.ι s)) (V.ι.stalkMap s)).mp huv
  have := Y.genericProjection_stalkMap_iso t
  have := Y.genericProjection_stalkMap_iso (u t)
  suffices hh : ((i ≫ Y.ψ a).stalkMap t).hom.FormallySmooth by
    rw [Scheme.Hom.stalkMap_comp] at hh
    exact (RingHom.FormallySmooth.respectsIso.cancel_right_isIso ((Y.ψ a).stalkMap (i t))
      (i.stalkMap t)).mp hh
  rw [← e, Scheme.Hom.stalkMap_comp]
  exact (RingHom.FormallySmooth.respectsIso.cancel_left_isIso (i.stalkMap (u t))
    (u.stalkMap t)).mpr hu

variable (Y) (P : Y.Pt D) (a : Id K)

private lemma act_stalk_base :
    ((Y.ψ a).stalkMap (Y.tangentPoint P)).hom.comp (stalkBase Y.π (Y.ψ a (Y.tangentPoint P))) =
      stalkBase Y.π (Y.tangentPoint P) := by
  apply sp_inj
  rw [sp_comp, sp_stalkBase, sp_stalkBase]
  change Spec.map ((Y.ψ a).stalkMap (Y.tangentPoint P)) ≫
    Y.X.fromSpecStalk (Y.ψ a (Y.tangentPoint P)) ≫ Y.π = _
  rw [← Category.assoc, Scheme.SpecMap_stalkMap_fromSpecStalk, Category.assoc, Y.over]

private lemma act_stalk_eval :
    (Y.tangentEval P).comp ((Y.ψ a).stalkMap (Y.tangentPoint P)).hom =
      Y.tangentEval (Y.act a P) := by
  apply sp_inj
  apply (cancel_mono (Y.X.fromSpecStalk (Y.ψ a (Y.tangentPoint P)))).mp
  refine Eq.trans ?_ (Y.sp_tangentEval (Y.act a P)).symm
  rw [sp_comp, Category.assoc]
  change sp (Y.tangentEval P) ≫ Spec.map ((Y.ψ a).stalkMap (Y.tangentPoint P)) ≫
    Y.X.fromSpecStalk (Y.ψ a (Y.tangentPoint P)) = P.val ≫ Y.ψ a
  rw [Scheme.SpecMap_stalkMap_fromSpecStalk, ← Category.assoc, Y.sp_tangentEval]

def tangentPush : Y.TangentSpace P →ₗ[D] Y.TangentSpace (Y.act a P) :=
  push _ (Y.act_stalk_base P a) (Y.act_stalk_eval P a)

theorem tangentVector_push (v : Y.TangentSpace P) :
    (Y.tangentVector (Y.act a P) (Y.tangentPush P a v)).map = (Y.tangentVector P v).map ≫ Y.ψ a := by
  change sp (dualHom (push _ (Y.act_stalk_base P a) (Y.act_stalk_eval P a) v)) ≫
      Y.X.fromSpecStalk (Y.ψ a (Y.tangentPoint P)) =
    (sp (dualHom v) ≫ Y.X.fromSpecStalk (Y.tangentPoint P)) ≫ Y.ψ a
  erw [dualHom_push, sp_comp, Category.assoc, Category.assoc]
  exact congrArg (sp (dualHom v) ≫ ·) (Scheme.SpecMap_stalkMap_fromSpecStalk (Y.ψ a))

theorem tangentPush_action (b : Y.returnSubmonoid P) (c : Y.returnSubmonoid (Y.act a P))
    (hbc : b.val = c.val) (v : Y.TangentSpace P) :
    Y.tangentPush P a (Y.tangentAction P b v) = Y.tangentAction (Y.act a P) c (Y.tangentPush P a v) := by
  apply Y.tangentVector_map_injective
  dsimp only
  rw [Y.tangentVector_push, Y.tangentVector_action, Y.tangentVector_action, Y.tangentVector_push,
    Category.assoc, Category.assoc, hbc, Y.commute]

variable {Y P}

def GenericEtaleOn.tangentPushEquiv (he : Y.GenericEtaleOn U)
    (hP : Y.tangentPoint P ∈ U) (ha : Y.tangentPoint (Y.act a P) ∈ U) :
    Y.TangentSpace P ≃ₗ[D] Y.TangentSpace (Y.act a P) := by
  have hx : Y.π (Y.tangentPoint P) = (⊥ : PrimeSpectrum (𝓞 K)) := by
    change (P.val ≫ Y.π) (closedPoint D) = _
    rw [P.property]
    exact genericMap_apply _
  exact LinearEquiv.ofBijective (Y.tangentPush P a) (bijective_push _ (Y.act_stalk_base P a)
    (Y.act_stalk_eval P a) (he.formallyEtale_stalkMap a hx hP ha))

#print axioms TangentMatrix.bijective_push
#print axioms GenericEtaleOn.formallyEtale_stalkMap
#print axioms tangentPush_action
#print axioms GenericEtaleOn.tangentPushEquiv
end Model
end TorsionFields.Geometry
