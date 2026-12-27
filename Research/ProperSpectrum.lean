import Research.ProperOrder
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Proper

namespace TorsionFields.Rigidity.ProperRealization

open AlgebraicGeometry CategoryTheory

universe u

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

/-- The order gives a finite flat, hence proper, morphism of schemes. -/
theorem finite_flat_proper [IsDedekindDomain A] [Module.Finite A B] [Module.IsTorsionFree A B]
    (m : Ideal A) :
    let π := Spec.map (CommRingCat.ofHom (algebraMap A (order B m)))
    IsFinite π ∧ Flat π ∧ IsProper π := by
  have h : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap A (order B m)))) :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  exact ⟨h, Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr flat), inferInstance⟩

/-- The induced morphism is over the base, including in the collapsing case. -/
theorem spec_over (f : B →ₐ[A] B) :
    Spec.map (CommRingCat.ofHom f.toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap A B)) =
      Spec.map (CommRingCat.ofHom (algebraMap A B)) := by
  rw [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext f.comp_algebraMap)

theorem spec_commute {f g : B →ₐ[A] B} (h : Function.Commute f g) :
    Spec.map (CommRingCat.ofHom f.toRingHom) ≫ Spec.map (CommRingCat.ofHom g.toRingHom) =
      Spec.map (CommRingCat.ofHom g.toRingHom) ≫ Spec.map (CommRingCat.ofHom f.toRingHom) := by
  rw [← Spec.map_comp, ← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext h))

end TorsionFields.Rigidity.ProperRealization
