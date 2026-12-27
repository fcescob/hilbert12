import Research.Geometry.VerticalBranch
import Research.Geometry.StableClosureBase

/-! Reduced point closures and the degrees of the maps between them. -/
noncomputable section
namespace TorsionFields.Geometry.VerticalBranch
open AlgebraicGeometry CategoryTheory TopologicalSpace CoprimeLifting
open Scheme.IdealSheafData

variable {X Y S : Scheme.{0}}

/-- The reduced closed subscheme supported on the specializations of `x`. -/
def pointClosure (x : X) : Scheme.{0} :=
  (vanishingIdeal (Closeds.closure {x})).subscheme

def pointClosureι (x : X) : pointClosure x ⟶ X :=
  (vanishingIdeal (Closeds.closure {x})).subschemeι

instance (x : X) : IsClosedImmersion (pointClosureι x) :=
  inferInstanceAs (IsClosedImmersion (vanishingIdeal (Closeds.closure {x})).subschemeι)

theorem range_pointClosureι (x : X) : Set.range (pointClosureι x) = closure {x} :=
  (range_subschemeι _).trans (coe_support_vanishingIdeal (Closeds.closure {x}))

instance (x : X) : IsIntegral (pointClosure x) := by
  refine (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr
    ⟨?_, StableClosure.reduced_vanishingIdeal (Closeds.closure {x})⟩
  rw [(pointClosureι x).isEmbedding.toHomeomorph.irreducibleSpace_iff,
    ← isIrreducible_iff_irreducibleSpace, range_pointClosureι]
  exact isIrreducible_singleton.closure

@[simp]
theorem pointClosureι_generic (x : X) : pointClosureι x (genericPoint (pointClosure x)) = x := by
  have h := (genericPoint_spec (pointClosure x)).image (pointClosureι x).continuous
  rw [Set.image_univ, range_pointClosureι, closure_closure] at h
  exact h.eq (isGenericPoint_def.mpr rfl)

/-- The structural morphism of the reduced closure. -/
abbrev pointClosureπ (π : X ⟶ S) (x : X) := pointClosureι x ≫ π

theorem pointClosure_proper (π : X ⟶ S) [IsProper π] (x : X) : IsProper (pointClosureπ π x) :=
  inferInstanceAs (IsProper (pointClosureι x ≫ π))

theorem pointClosure_flat {O : Type} [CommRing O] [IsDedekindDomain O]
    (π : X ⟶ Spec (CommRingCat.of O)) (x : X) (hx : π x = (⊥ : PrimeSpectrum O)) :
    Flat (pointClosureπ π x) :=
  StableClosure.flat_closure π {x} (Set.singleton_subset_iff.mpr hx)

private theorem exists_pointClosureMap (f : X ⟶ Y) (x : X) :
    ∃ g : pointClosure x ⟶ pointClosure (f x), g ≫ pointClosureι (f x) = pointClosureι x ≫ f := by
  apply StableClosure.exists_lift
  rw [range_pointClosureι]
  rintro _ ⟨z, rfl⟩
  have h : Set.MapsTo f {x} {f x} := Set.mapsTo_singleton.mpr rfl
  exact h.closure f.continuous ((range_pointClosureι x).le (Set.mem_range_self z))

/-- The restriction to reduced closures; in particular this does not require `x` fixed. -/
def pointClosureMap (f : X ⟶ Y) (x : X) : pointClosure x ⟶ pointClosure (f x) :=
  (exists_pointClosureMap f x).choose

@[reassoc]
theorem pointClosureMap_ι (f : X ⟶ Y) (x : X) :
    pointClosureMap f x ≫ pointClosureι (f x) = pointClosureι x ≫ f :=
  (exists_pointClosureMap f x).choose_spec

theorem pointClosureMap_π {π : X ⟶ S} {ρ : Y ⟶ S} {f : X ⟶ Y} (hf : f ≫ ρ = π) (x : X) :
    pointClosureMap f x ≫ pointClosureπ ρ (f x) = pointClosureπ π x := by
  rw [pointClosureπ, pointClosureMap_ι_assoc, hf]

instance pointClosureMap_finite (f : X ⟶ Y) [IsFinite f] (x : X) :
    IsFinite (pointClosureMap f x) := by
  have : IsFinite (pointClosureMap f x ≫ pointClosureι (f x)) := by
    rw [pointClosureMap_ι]
    infer_instance
  exact .of_comp _ (pointClosureι (f x))

instance pointClosureMap_dominant (f : X ⟶ Y) (x : X) : IsDominant (pointClosureMap f x) := by
  have h : pointClosureMap f x (genericPoint (pointClosure x)) =
      genericPoint (pointClosure (f x)) := by
    apply (pointClosureι (f x)).injective
    rw [← Scheme.Hom.comp_apply, pointClosureMap_ι, Scheme.Hom.comp_apply,
      pointClosureι_generic, pointClosureι_generic]
  refine ⟨denseRange_iff_closure_range.mpr (Set.univ_subset_iff.mp ?_)⟩
  rw [← (genericPoint_spec (pointClosure (f x))).def]
  exact closure_mono (Set.singleton_subset_iff.mpr ⟨_, h⟩)

theorem residueFieldMap_surjective (i : X ⟶ Y) [SurjectiveOnStalks i] (x : X) :
    Function.Surjective (i.residueFieldMap x).hom := by
  intro a
  obtain ⟨b, rfl⟩ := X.residue_surjective x a
  obtain ⟨c, rfl⟩ := i.stalkMap_surjective x b
  exact ⟨Y.residue (i x) c, ConcreteCategory.congr_hom (Scheme.residue_residueFieldMap i x) c⟩

private lemma fieldDegree_surjective {K L : Type} [Field K] [Field L]
    (g : K →+* L) (h : Function.Surjective g) : fieldDegree g = 1 := by
  let := g.toAlgebra
  exact Module.finrank_of_bijective_algebraMap ⟨g.injective, h⟩

theorem residueDegree_of_surjectiveOnStalks (i : X ⟶ Y) [SurjectiveOnStalks i] (x : X) :
    i.residueDegree x = 1 :=
  fieldDegree_surjective _ (residueFieldMap_surjective i x)

/-- At the generic point the residue degree is the actual function field degree. -/
theorem degree_eq_residueDegree_generic [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) [IsDominant f] : degree f = f.residueDegree (genericPoint X) := by
  let x := genericPoint X
  let e : Y.functionField ⟶ Y.presheaf.stalk (f x) :=
    Y.presheaf.stalkSpecializes (Specializes.of_eq (map_generic f))
  have he : Function.Surjective e := by
    suffices ∀ (y : Y) (h : y = genericPoint Y),
        Function.Surjective (Y.presheaf.stalkSpecializes (Specializes.of_eq h)) from
      this _ (map_generic f)
    rintro _ rfl
    rw [TopCat.Presheaf.stalkSpecializes_refl]
    exact Function.surjective_id
  have hX : fieldDegree (X.residue x).hom = 1 :=
    fieldDegree_surjective _ (X.residue_surjective x)
  have hY : fieldDegree (e ≫ Y.residue (f x)).hom = 1 :=
    fieldDegree_surjective _ ((Y.residue_surjective _).comp he)
  have h : functionFieldHom f ≫ X.residue x = (e ≫ Y.residue (f x)) ≫ f.residueFieldMap x := by
    rw [Category.assoc e, Scheme.residue_residueFieldMap, ← Category.assoc]
    rfl
  have hd := congrArg (fun g : Y.functionField ⟶ X.residueField x ↦ fieldDegree g.hom) h
  change fieldDegree ((X.residue x).hom.comp (functionFieldHom f).hom) =
    fieldDegree ((f.residueFieldMap x).hom.comp (e ≫ Y.residue (f x)).hom) at hd
  rw [fieldDegree_comp, fieldDegree_comp, hX, hY, mul_one, one_mul] at hd
  exact hd

theorem degree_pointClosureMap (f : X ⟶ Y) (x : X) :
    degree (pointClosureMap f x) = f.residueDegree x := by
  have h := congrArg (fun g : pointClosure x ⟶ Y ↦ g.residueDegree (genericPoint (pointClosure x)))
    (pointClosureMap_ι f x)
  rw [degree_eq_residueDegree_generic]
  simpa only [residueDegree_comp, residueDegree_of_surjectiveOnStalks (pointClosureι _),
    pointClosureι_generic, one_mul, mul_one] using h

#print axioms pointClosureι_generic
#print axioms pointClosure_proper
#print axioms pointClosure_flat
#print axioms pointClosureMap_π
#print axioms pointClosureMap_finite
#print axioms pointClosureMap_dominant
#print axioms degree_eq_residueDegree_generic
#print axioms degree_pointClosureMap
end TorsionFields.Geometry.VerticalBranch
