import Mathlib.AlgebraicGeometry.Stalk

noncomputable section

namespace TorsionFields.Geometry.Disk

open AlgebraicGeometry CategoryTheory

universe u
variable {X : Scheme.{u}}

/-- The pullback on the local ring at a fixed point. -/
def loop (F : X ⟶ X) (y : X) (h : F y = y) :
    X.presheaf.stalk y →+* X.presheaf.stalk y :=
  ((X.presheaf.stalkCongr (show Inseparable y (F y) from congrArg nhds h.symm)).hom ≫
    F.stalkMap y).hom

instance (F : X ⟶ X) (y : X) (h : F y = y) : IsLocalHom (loop F y h) := by
  unfold loop
  infer_instance

@[reassoc]
lemma loop_fromSpecStalk (F : X ⟶ X) (y : X) (h : F y = y) :
    Spec.map (CommRingCat.ofHom (loop F y h)) ≫ X.fromSpecStalk y = X.fromSpecStalk y ≫ F := by
  change Spec.map (X.presheaf.stalkSpecializes (specializes_of_eq h) ≫ F.stalkMap y) ≫ _ = _
  rw [Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
    Scheme.SpecMap_stalkMap_fromSpecStalk]

/-- The stalk inclusion characterizes the pullback on the local ring. -/
lemma loop_eq_iff (F : X ⟶ X) (y : X) (h : F y = y)
    (g : X.presheaf.stalk y →+* X.presheaf.stalk y) :
    loop F y h = g ↔ Spec.map (CommRingCat.ofHom g) ≫ X.fromSpecStalk y =
      X.fromSpecStalk y ≫ F := by
  rw [← loop_fromSpecStalk F y h, cancel_mono, Spec.map_injective.eq_iff,
    CommRingCat.hom_ext_iff, eq_comm]
  rfl

@[simp]
lemma loop_id (y : X) : loop (𝟙 X) y rfl = RingHom.id _ := by
  apply (loop_eq_iff (𝟙 X) y rfl _).mpr
  rw [CommRingCat.ofHom_id, Spec.map_id, Category.id_comp, Category.comp_id]

lemma loop_comp (F G : X ⟶ X) (y : X) (hF : F y = y) (hG : G y = y) :
    loop (F ≫ G) y (by rw [Scheme.Hom.comp_apply, hF, hG]) =
      (loop F y hF).comp (loop G y hG) := by
  rw [loop_eq_iff, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc,
    loop_fromSpecStalk, loop_fromSpecStalk_assoc]

end TorsionFields.Geometry.Disk
