import Research.Geometry.CMRealization
import Research.Geometry.CMUnitFrob

noncomputable section
namespace TorsionFields.Geometry.CMModel.HasFormula
open AlgebraicGeometry CategoryTheory NumberField New CMReflex
open scoped MonoidalCategory

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
  {B : Row K} [CMType (field B)] {L : IntermediateField K ℂ} [NumberField L]
  [IsGalois K L] {G : GoodModel (field B) L L.val.toRingHom} (H : HasFormula B G)

/-- The field of the projected marking is unramified at every place prime to
its level, including every finite place for a level-one marking. -/
theorem unramified_pointField (v : Place K) {n : ℕ} (hn : n ≠ 0) (hc : n.Coprime (norm v))
    (P : 𝟙_ _ ⟶ G.X) (hp : n • P = 0) :
    Algebra.IsUnramifiedIn (𝓞 (H.model.pointField (H.point P))) v.asIdeal := by
  let E := H.model.pointField (H.point P)
  have ho := (H.finite_point_iff P).mpr ⟨n, hn, hp⟩
  have hd := H.model.defined_of_finiteOrbit ho
  have : FiniteDimensional K E := (H.model.defined_iff _).mp hd
  have : NumberField E := NumberField.of_module_finite K E
  have : IsAbelianGalois K E := H.model.finiteOrbit_abelian _ hd ho
  intro W hW hw
  let w : Place E := ⟨W, hW, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot W⟩
  refine (recK_fixes_local_units_iff_unramified E v).mp ?_ w hw
  intro u hu
  obtain ⟨γ, hγ⟩ := complex_restrict_surjective (KAb K) (recK K (IdeleGroup.finitePlaceIdele v u))
  have hP : H.model.change γ.toAlgHom (H.point P) = H.point P :=
    Subtype.ext (H.unit_fixes v n hn hc P hp γ u hu hγ)
  rw [← hγ]
  intro x hx
  exact Subtype.ext ((γ.restrictNormal_apply (KAb K) x).trans
    ((H.model.change_eq_iff γ (H.point P)).mp hP x hx))

#print axioms unramified_pointField

end TorsionFields.Geometry.CMModel.HasFormula
