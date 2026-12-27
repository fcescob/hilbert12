import Research.Geometry.TangentDisk

/-! Extending a generic section and specializing its return identities by the
valuative criterion, over the complete base or any other valuation ring. -/
noncomputable section
namespace TorsionFields.Geometry
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ReturnComparison

namespace Disk

variable {O F : Type} [CommRing O] [IsDomain O] [ValuationRing O] [Field F]
  [Algebra O F] [IsFractionRing O F] {X : Scheme.{0}} {π : X ⟶ Spec (CommRingCat.of O)}
  [IsSeparated π] {z : Spec (CommRingCat.of O) ⟶ X} {U : X ⟶ X}

lemma section_fixed_of_generic (hz : z ≫ π = 𝟙 _) (ho : U ≫ π = π)
    (h : sp (algebraMap O F) ≫ z ≫ U = sp (algebraMap O F) ≫ z) : z ≫ U = z := by
  let S : ValuativeCommSq π := ⟨O, F, sp (algebraMap O F) ≫ z, 𝟙 _,
    ⟨by rw [Category.assoc, hz]⟩⟩
  let t : S.commSq.LiftStruct := ⟨z ≫ U, h, by rw [Category.assoc, ho, hz]⟩
  let s : S.commSq.LiftStruct := ⟨z, rfl, hz⟩
  exact congrArg CommSq.LiftStruct.l ((IsSeparated.valuativeCriterion π S).elim t s)

end Disk

namespace Model
variable {K D O F : Type} [Field K] [NumberField K] [Field D] [Algebra K D]
  [CommRing O] [IsDomain O] [ValuationRing O] [Field F] [Algebra O F] [IsFractionRing O F]
  {Y : Model K} {P : Y.Pt D} {X : Scheme.{0}} {g : Spec (CommRingCat.of O) ⟶ Base K}
  {j : X ⟶ pullback Y.π g} [IsClosedImmersion j]
  {z : Spec (CommRingCat.of O) ⟶ X} {U : X ⟶ X} {a : Id K}

/-- Any restriction of an ideal operator returning to the generic point
also returns to its integral section, including at the bad primes. -/
theorem section_fixed_of_act {e : D →+* F} (hz : z ≫ j ≫ pullback.snd Y.π g = 𝟙 _)
    (hP : sp (algebraMap O F) ≫ z ≫ j ≫ pullback.fst Y.π g = sp e ≫ P.val)
    (hU : U ≫ j = j ≫ Y.baseEnd g a) (ha : Y.act a P = P) : z ≫ U = z := by
  have ho : U ≫ j ≫ pullback.snd Y.π g = j ≫ pullback.snd Y.π g := by
    rw [← Category.assoc, hU, Category.assoc, Y.baseEnd_snd]
  apply Disk.section_fixed_of_generic (F := F) hz ho
  rw [← cancel_mono j]
  apply pullback.hom_ext
  · have hp : P.val ≫ Y.ψ a = P.val := congrArg Subtype.val ha
    simp only [Category.assoc]
    rw [← Category.assoc U, hU, Category.assoc j, Y.baseEnd_fst, ← Category.assoc j,
      ← Category.assoc z, ← Category.assoc, hP, Category.assoc, hp]
  · simp only [Category.assoc, ho]

/-- Properness extends a generic point to the pullback. Every ideal returning
to the point fixes the resulting integral section. -/
theorem exists_return_section [IsProper Y.π] (P : Y.Pt D) (e : D →+* F)
    (hg : sp (algebraMap O F) ≫ g = sp e ≫ genericMap K D) :
    ∃ s : Spec (CommRingCat.of O) ⟶ pullback Y.π g,
      s ≫ pullback.snd Y.π g = 𝟙 _ ∧
      sp (algebraMap O F) ≫ s ≫ pullback.fst Y.π g = sp e ≫ P.val ∧
      ∀ a, Y.act a P = P → s ≫ Y.baseEnd g a = s := by
  have h : (sp e ≫ P.val) ≫ Y.π = sp (algebraMap O F) ≫ g := by
    rw [Category.assoc, P.property, hg]
  let S : ValuativeCommSq Y.π := ⟨O, F, sp e ≫ P.val, g, ⟨h⟩⟩
  have hproper : IsProper Y.π := inferInstance
  rw [IsProper.eq_valuativeCriterion] at hproper
  obtain ⟨t⟩ := hproper.1.1.1 S
  let s := pullback.lift t.default.l (𝟙 _) (show t.default.l ≫ Y.π = 𝟙 _ ≫ g from
    t.default.fac_right.trans (Category.id_comp g).symm)
  have hs : s ≫ pullback.snd Y.π g = 𝟙 _ := pullback.lift_snd ..
  have hp : sp (algebraMap O F) ≫ s ≫ pullback.fst Y.π g = sp e ≫ P.val := by
    rw [show s ≫ pullback.fst Y.π g = t.default.l from pullback.lift_fst ..]
    exact t.default.fac_left
  refine ⟨s, hs, hp, fun a ha => ?_⟩
  apply section_fixed_of_act (j := 𝟙 (pullback Y.π g)) (e := e) _ _ _ ha
  · rwa [Category.id_comp]
  · rwa [Category.id_comp]
  · rw [Category.id_comp, Category.comp_id]

end Model

#print axioms Model.exists_return_section
#print axioms Model.section_fixed_of_act
end TorsionFields.Geometry
