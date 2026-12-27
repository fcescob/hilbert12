import Lib.Shimura.AbelianScheme.Basic

/-! Order-linear maps between group schemes over *different* bases, including
those over a field automorphism. All identities are on the original schemes,
so composing several such maps requires no reassociation of pullbacks. -/
noncomputable section
namespace TorsionFields.Geometry.CMModel
open AlgebraicGeometry CategoryTheory New

variable {S T U : Scheme.{0}} {R : Type} [Ring R]
  {A : Over S} {B : Over T} {C : Over U} [AddObj A] [AddObj B] [AddObj C]
  [ModuleObj R A] [ModuleObj R B] [ModuleObj R C]
  {s : S ⟶ T} {t : T ⟶ U} {f : A.left ⟶ B.left} {g : B.left ⟶ C.left}

/-- The order on the fibres is not conjugated: precisely the base morphism varies. -/
structure RelativeLinear (R : Type) [Ring R] (A : Over S) (B : Over T)
    [AddObj A] [AddObj B] [ModuleObj R A] [ModuleObj R B]
    (s : S ⟶ T) (f : A.left ⟶ B.left) : Prop where
  «over» : f ≫ B.hom = A.hom ≫ s
  linear {X : Over S} : IsLinearMap R
    (fun x : X ⟶ A => (Over.map s).map x ≫ (Over.homMk f «over» : (Over.map s).obj A ⟶ B))

namespace RelativeLinear

/-- Apply a semilinear map to a point over an arbitrary test scheme. -/
def onPoints (h : RelativeLinear R A B s f) {X : Scheme.{0}} (u : X ⟶ S) :
    (Over.mk u ⟶ A) →ₗ[R] (Over.mk (u ≫ s) ⟶ B) := h.linear.mk'

lemma onPoints_left (h : RelativeLinear R A B s f) {X : Scheme.{0}} (u : X ⟶ S)
    (x : Over.mk u ⟶ A) : (h.onPoints u x).left = x.left ≫ f := rfl

lemma of_baseChange {p : (Over.map s).obj A ⟶ B} (h : IsGroupBaseChange (R := R) s p) :
    RelativeLinear R A B s p.left := ⟨p.w,h.linear⟩

lemma of_linear (R : Type) [Ring R] [ModuleObj R A]
    {D : Over S} [AddObj D] [ModuleObj R D] (u : A ⟶ D) [IsLinear (R := R) u] :
    RelativeLinear R A D (𝟙 _) u.left := by
  refine ⟨by rw [u.w,Category.comp_id],fun {X} => ?_⟩
  let j : (Over.map (𝟙 S)).obj X ⟶ X := Over.homMk (𝟙 _) (by simp)
  have he : (fun x : X ⟶ A => (Over.map (𝟙 S)).map x ≫
      (Over.homMk u.left (by simp) : (Over.map (𝟙 S)).obj A ⟶ D)) =
      fun x => j ≫ x ≫ u := by
    funext x
    exact Over.OverMorphism.ext (Category.id_comp _).symm
  rw [he]
  exact ⟨fun x y => by rw [add_comp,comp_add],fun r x => by rw [IsLinear.smul_comp,ModuleObj.comp_smul]⟩

lemma comp (h : RelativeLinear R A B s f) (k : RelativeLinear R B C t g) :
    RelativeLinear R A C (s ≫ t) (f ≫ g) := by
  have hw : (f ≫ g) ≫ C.hom = A.hom ≫ s ≫ t := by rw [Category.assoc,k.over,← Category.assoc,h.over,Category.assoc]
  refine ⟨hw,fun {X} => ?_⟩
  let j : (Over.map (s ≫ t)).obj X ⟶ (Over.map t).obj ((Over.map s).obj X) :=
    Over.homMk (𝟙 _) (by simp)
  let H : (X ⟶ A) →ₗ[R] ((Over.map s).obj X ⟶ B) := h.linear.mk'
  let G : ((Over.map s).obj X ⟶ B) →ₗ[R] ((Over.map t).obj ((Over.map s).obj X) ⟶ C) := k.linear.mk'
  have he : (fun x : X ⟶ A => (Over.map (s ≫ t)).map x ≫
      (Over.homMk (f ≫ g) hw : (Over.map (s ≫ t)).obj A ⟶ C)) = fun x => j ≫ G (H x) := by
    funext x
    apply Over.OverMorphism.ext
    change x.left ≫ f ≫ g = 𝟙 _ ≫ (x.left ≫ f) ≫ g
    rw [Category.id_comp,Category.assoc]
  rw [he]
  exact ⟨fun x y => by rw [map_add,map_add,comp_add],
    fun r x => by rw [map_smul,map_smul,ModuleObj.comp_smul]⟩

lemma smul_comp (h : RelativeLinear R A B s f) (r : R) :
    (r • 𝟙 A).left ≫ f = f ≫ (r • 𝟙 B).left := by
  let p : (Over.map s).obj A ⟶ B := Over.homMk f h.over
  have e : (Over.map s).map (r • 𝟙 A) ≫ p = p ≫ (r • 𝟙 B) := by
    rw [ModuleObj.comp_smul,Category.comp_id]
    exact (h.linear.map_smul r (𝟙 A)).trans (by rw [CategoryTheory.Functor.map_id,Category.id_comp])
  exact congrArg CommaMorphism.left e

lemma nsmul_comp (h : RelativeLinear R A B s f) (n : ℕ) :
    (n • 𝟙 A).left ≫ f = f ≫ (n • 𝟙 B).left := by
  simpa only [Nat.cast_smul_eq_nsmul] using h.smul_comp (n : R)

/-- A relative map becomes an honest order-linear morphism after passing to
the target fibre. This includes arbitrary markings, not only pullbacks. -/
theorem factor {B' : Over S} [AddObj B'] [ModuleObj R B']
    {p : (Over.map s).obj B' ⟶ B} (h : RelativeLinear R A B s f)
    (hp : IsGroupBaseChange (R := R) s p) :
    ∃! u : A ⟶ B', IsLinear (R := R) u ∧ u.left ≫ p.left = f := by
  let q : (Over.map s).obj A ⟶ B := Over.homMk f h.over
  let u := hp.pointEquiv.symm q
  have hu : hp.pointEquiv u = q := hp.pointEquiv.apply_symm_apply q
  have he (X : Over S) (x : X ⟶ A) : hp.pointEquiv (x ≫ u) = (Over.map s).map x ≫ q := by
    rw [IsGroupBaseChange.pointEquiv_apply,Functor.map_comp,Category.assoc]
    exact congrArg ((Over.map s).map x ≫ ·) hu
  have ha : IsAdditive u := by
    apply isAdditive_of_universal
    apply hp.pointEquiv.injective
    rw [map_add,he,he,he]
    exact h.linear.map_add _ _
  refine ⟨u,⟨⟨fun c => ?_⟩,congrArg CommaMorphism.left hu⟩,?_⟩
  · apply hp.pointEquiv.injective
    rw [map_smul,he,hu]
    exact (h.linear.map_smul c (𝟙 A)).trans (by rw [CategoryTheory.Functor.map_id,Category.id_comp])
  · rintro a ⟨_,ea⟩
    apply hp.pointEquiv.injective
    rw [hu]
    exact Over.OverMorphism.ext ea

/-- Base change along a commutative square of base morphisms. -/
theorem lift {S' : Scheme.{0}} {b : S' ⟶ S} {c : S' ⟶ T}
    {A' B' : Over S'} [AddObj A'] [AddObj B'] [ModuleObj R A'] [ModuleObj R B']
    {p : (Over.map b).obj A' ⟶ A} {q : (Over.map c).obj B' ⟶ B}
    (h : RelativeLinear R A B s f) (hp : IsGroupBaseChange (R := R) b p)
    (hq : IsGroupBaseChange (R := R) c q) (e : b ≫ s = c) :
    ∃! u : A' ⟶ B', IsLinear (R := R) u ∧ u.left ≫ q.left = p.left ≫ f := by
  have k := (of_baseChange hp).comp h
  rw [e] at k
  exact k.factor hq

#print axioms of_linear
#print axioms comp
#print axioms factor
#print axioms lift
end RelativeLinear
end TorsionFields.Geometry.CMModel
