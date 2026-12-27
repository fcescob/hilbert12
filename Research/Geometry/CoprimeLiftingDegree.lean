import Research.Geometry.CoprimeLiftingAffine
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.RingTheory.LocalProperties.IntegrallyClosed

/-! Function field maps, degrees of iterates, and normality on affine charts. -/
noncomputable section
namespace TorsionFields.Geometry.CoprimeLifting
open AlgebraicGeometry CategoryTheory TopologicalSpace
universe u

variable {X Y Z : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsIntegral Z]

lemma map_generic (f : X ⟶ Y) [IsDominant f] : f (genericPoint X) = genericPoint Y := by
  have h := (genericPoint_spec X).image f.continuous
  rw [Set.image_univ, f.denseRange.closure_range] at h
  exact h.eq (genericPoint_spec Y)

/-- Pullback on function fields is the map on the stalks at the generic points. -/
def functionFieldHom (f : X ⟶ Y) [IsDominant f] : Y.functionField ⟶ X.functionField :=
  Y.presheaf.stalkSpecializes (Specializes.of_eq (map_generic f)) ≫ f.stalkMap (genericPoint X)

@[reassoc]
lemma germ_functionFieldHom (f : X ⟶ Y) [IsDominant f] (U : Y.Opens)
    (hy : genericPoint Y ∈ U) (hx : genericPoint X ∈ f ⁻¹ᵁ U) :
    Y.presheaf.germ U (genericPoint Y) hy ≫ functionFieldHom f =
      f.app U ≫ X.presheaf.germ (f ⁻¹ᵁ U) (genericPoint X) hx := by
  rw [functionFieldHom, TopCat.Presheaf.germ_stalkSpecializes_assoc, Scheme.Hom.germ_stalkMap]

lemma functionFieldHom_appLE (f : X ⟶ Y) [IsDominant f] (U : Y.Opens) (V : X.Opens)
    [Nonempty U] [Nonempty V] (e : V ≤ f ⁻¹ᵁ U) (x : Γ(Y, U)) :
    (functionFieldHom f).hom (algebraMap Γ(Y, U) Y.functionField x) =
      algebraMap Γ(X, V) X.functionField ((f.appLE U V e).hom x) := by
  have he : Y.germToFunctionField U ≫ functionFieldHom f =
      f.appLE U V e ≫ X.germToFunctionField V := by
    rw [Scheme.Hom.appLE, Category.assoc, Scheme.germToFunctionField,
      Scheme.germToFunctionField, TopCat.Presheaf.germ_res, functionFieldHom,
      TopCat.Presheaf.germ_stalkSpecializes_assoc, Scheme.Hom.germ_stalkMap]
  exact ConcreteCategory.congr_hom he x

lemma functionFieldHom_app (f : X ⟶ Y) [IsDominant f] (U : Y.Opens)
    [Nonempty U] [Nonempty (f ⁻¹ᵁ U)] (x : Γ(Y, U)) :
    (functionFieldHom f).hom (algebraMap Γ(Y, U) Y.functionField x) =
      algebraMap Γ(X, f ⁻¹ᵁ U) X.functionField ((f.app U).hom x) := by
  rw [Scheme.Hom.app_eq_appLE]
  exact functionFieldHom_appLE ..

lemma functionFieldHom_comp (f : X ⟶ Y) (g : Y ⟶ Z) [IsDominant f] [IsDominant g] :
    functionFieldHom (f ≫ g) = functionFieldHom g ≫ functionFieldHom f := by
  apply Z.presheaf.stalk_hom_ext
  intro U hU
  have hy : genericPoint Y ∈ g ⁻¹ᵁ U := by
    change g (genericPoint Y) ∈ U
    rwa [map_generic]
  have hx : genericPoint X ∈ f ⁻¹ᵁ (g ⁻¹ᵁ U) := by
    change f (genericPoint X) ∈ g ⁻¹ᵁ U
    rwa [map_generic]
  rw [germ_functionFieldHom (f ≫ g) U hU hx, germ_functionFieldHom_assoc g U hU hy,
    germ_functionFieldHom f _ hy hx, Scheme.Hom.comp_app]
  exact Category.assoc _ _ _

lemma functionFieldHom_id : functionFieldHom (𝟙 X) = 𝟙 X.functionField := by
  apply X.presheaf.stalk_hom_ext
  intro U hU
  rw [germ_functionFieldHom (𝟙 X) U hU hU, Category.comp_id]
  exact Category.id_comp _

/-- The actual function field degree of a dominant morphism. -/
def degree (f : X ⟶ Y) [IsDominant f] : ℕ := fieldDegree (functionFieldHom f).hom

lemma degree_comp (f : X ⟶ Y) (g : Y ⟶ Z) [IsDominant f] [IsDominant g] :
    degree (f ≫ g) = degree g * degree f := by
  unfold degree
  rw [functionFieldHom_comp]
  exact fieldDegree_comp _ _

lemma degree_id : degree (𝟙 X) = 1 := by
  rw [degree, functionFieldHom_id]
  exact fieldDegree_id

instance dominant_pow (f : End X) [IsDominant f] (n : ℕ) : IsDominant (f ^ n) := by
  induction n with
  | zero => rw [pow_zero, End.one_def]; infer_instance
  | succ n ih => rw [pow_succ, End.mul_def]; infer_instance

instance finite_pow (f : End X) [IsFinite f] (n : ℕ) : IsFinite (f ^ n) := by
  induction n with
  | zero => rw [pow_zero, End.one_def]; infer_instance
  | succ n ih => rw [pow_succ, End.mul_def]; infer_instance

lemma degree_pow (f : End X) [IsDominant f] (n : ℕ) : degree (f ^ n) = degree f ^ n := by
  induction n with
  | zero => simp only [pow_zero, End.one_def, degree_id]
  | succ n ih => simp only [pow_succ, End.mul_def, degree_comp, ih]

/-- Normality of the stalks gives the precise normality hypothesis needed
for specialization on every nonempty affine chart. -/
lemma normal_sections (hn : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    {U : X.Opens} [Nonempty U] (hU : IsAffineOpen U) : IsIntegrallyClosed Γ(X, U) := by
  apply IsIntegrallyClosed.of_localization_maximal
  intro p _ hp
  let t : Spec Γ(X, U) := ⟨p, hp.isPrime⟩
  have ht : hU.fromSpec t ∈ U := (hU.range_fromSpec ▸ Set.mem_range_self t :
    hU.fromSpec t ∈ (U : Set X))
  let := X.presheaf.algebra_section_stalk (⟨hU.fromSpec t, ht⟩ : U)
  have : IsLocalization p.primeCompl (X.presheaf.stalk (hU.fromSpec t)) :=
    hU.isLocalization_stalk' t ht
  have := hn (hU.fromSpec t)
  exact IsIntegrallyClosed.of_equiv
    (IsLocalization.algEquiv p.primeCompl (X.presheaf.stalk (hU.fromSpec t))
      (Localization.AtPrime p)).toRingEquiv

end TorsionFields.Geometry.CoprimeLifting

#print axioms TorsionFields.Geometry.CoprimeLifting.degree_pow
#print axioms TorsionFields.Geometry.CoprimeLifting.normal_sections
