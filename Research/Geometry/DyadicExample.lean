import Research.Geometry.DyadicModel
import Research.Geometry.DyadicPeriod
import Research.Geometry.DyadicSeparation
import Research.Geometry.Coproduct
import Research.Geometry.ProperPeriod

/-! The two point fields differ on an actual positive-dimensional scheme over
`ℤ`. The second component keeps the fiber at two nonempty. -/
noncomputable section
namespace TorsionFields.Geometry.Dyadic
open AlgebraicGeometry CategoryTheory NumberField IntermediateField ReturnComparison

private lemma identity_frobenius (v : Place ℚ) :
    FrobeniusAt (𝟙 (Base ℚ)) (𝟙 _) v := by
  intro R _ i _ F _ P hP
  rw [Category.comp_id] at hP
  have hi : F.comp i = i := base_ext _ _
  rw [Category.comp_id,hP]
  change sp i = sp F ≫ sp i
  rw [← sp_comp,hi]

/-- The extra copy of `Spec ℤ` with the identity action. -/
def base : Model ℚ where
  X := Base ℚ
  π := 𝟙 _
  ψ _ := 𝟙 _
  «over» _ := Category.id_comp _
  one := rfl
  mul _ _ := (Category.id_comp _).symm
  frobenius := identity_frobenius

private lemma base_field (p : base.Pt ℂ → Prop) : base.fieldOf p = ⊥ := by
  apply bot_unique
  apply (base.fieldOf_le_iff p _).mpr
  intro P _ _
  apply (base.descends_iff P _).mp
  let E : IntermediateField ℚ ℂ := ⊥
  let Q : base.Pt E := ⟨genericMap ℚ E,Category.comp_id _⟩
  refine ⟨Q,Subtype.ext ?_⟩
  exact (Category.comp_id _).symm.trans
    ((base.change E.val Q).property.trans (P.property.symm.trans (Category.comp_id _)))

/-- `Gₘ` over `ℤ[1/2]`, with the fourth power at two, disjointly joined to
`Spec ℤ`. Every closed fiber of the result has a point. -/
def exampleModel := model.coproduct base

theorem nonempty_fibers : ∀ v : Place ℚ, Nonempty {x : exampleModel.X | exampleModel.π x =
    ⟨v.asIdeal,inferInstance⟩} := by
  intro v
  let z : base.X := ⟨v.asIdeal,inferInstance⟩
  refine ⟨⟨(Limits.coprod.inr : base.X ⟶ exampleModel.X) z,?_⟩⟩
  exact congrArg (fun f : base.X ⟶ Base ℚ => f z) (Limits.coprod.inr_desc model.π base.π)

theorem example_fields : 1 ≤ exampleModel.dim ∧
    exampleModel.periodicField = adjoin ℚ {z : ℂ | ∃ k : ℕ, z ^ (2 ^ k) = 1} ∧
    exampleModel.finiteField = fullCyclotomic ℚ := by
  have hp := periodicField_eq model point point_bijective.1 act_point point_bijective.2 pointField_point
  have hf := finiteField_eq model point point_bijective.1 act_point point_bijective.2 pointField_point
  unfold exampleModel
  rw [Model.dim_coproduct,Model.periodicField_coproduct,Model.finiteField_coproduct,hp,hf,
    show base.periodicField = ⊥ from base_field _,show base.finiteField = ⊥ from base_field _,
    sup_bot_eq,sup_bot_eq]
  exact ⟨one_le_dim.trans (le_max_left _ _),rfl,rfl⟩

/-- Both the real cyclotomic lower bound and equality with the finite-orbit
field fail if properness is dropped. -/
theorem open_counterexample : ¬ IsProper exampleModel.π ∧
    ¬ realCyclotomic ℚ ≤ exampleModel.periodicField ∧
    exampleModel.periodicField < exampleModel.finiteField := by
  obtain ⟨_,hp,hf⟩ := example_fields
  have h : ¬ exampleModel.finiteField ≤ exampleModel.periodicField := by
    rw [hp,hf]; exact not_fullCyclotomic_le
  exact ⟨fun _ => h exampleModel.periodicField_eq_finiteField.ge,
    by rw [hp]; exact not_realCyclotomic_le,lt_of_le_not_ge exampleModel.periodicField_le_finiteField h⟩

#print axioms example_fields
#print axioms open_counterexample
end TorsionFields.Geometry.Dyadic
