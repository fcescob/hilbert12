import Research.Geometry.NormalVarietyBasic

/-! Dominant maps lift functorially to the generic normalizations. In
particular, commuting finite endomorphisms lift without changing degrees. -/
noncomputable section
namespace TorsionFields.Geometry.VerticalBranch
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace CoprimeLifting

variable {X Y Z : Scheme.{0}} [IsIntegral X] [IsIntegral Y] [IsIntegral Z]

/-- Over a dominant map, two lifts to the finite normalization agree:
they agree over its isomorphism locus, and the normalization is separated. -/
theorem normalMap_ext [IsFinite (normalMap Y)] {f g : X ⟶ normalVariety Y}
    [IsDominant (f ≫ normalMap Y)] (e : f ≫ normalMap Y = g ≫ normalMap Y) : f = g := by
  obtain ⟨U, hU, h⟩ := normalMap_iso_open Y
  let V := (f ≫ normalMap Y) ⁻¹ᵁ U
  let W := normalMap Y ⁻¹ᵁ U
  have hx : genericPoint X ∈ V := by
    change (f ≫ normalMap Y) (genericPoint X) ∈ U
    rw [map_generic]
    exact ((genericPoint_spec Y).mem_open_set_iff U.isOpen).mpr (by simpa using hU.nonempty)
  have : IsDominant V.ι := ⟨by rw [DenseRange, Scheme.Opens.range_ι]; exact V.isOpen.dense ⟨_, hx⟩⟩
  refine ext_of_isDominant_of_isSeparated (normalMap Y) e V.ι ?_
  have hf : Set.range (V.ι ≫ f) ⊆ Set.range W.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    exact x.property
  have hg : Set.range (V.ι ≫ g) ⊆ Set.range W.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    change (g ≫ normalMap Y) x.val ∈ U
    rw [← e]
    exact x.property
  have eq : IsOpenImmersion.lift W.ι _ hf = IsOpenImmersion.lift W.ι _ hg := by
    rw [← cancel_mono (normalMap Y ∣_ U), ← cancel_mono U.ι, Category.assoc, Category.assoc,
      morphismRestrict_ι, IsOpenImmersion.lift_fac_assoc, IsOpenImmersion.lift_fac_assoc,
      Category.assoc, Category.assoc, e]
  rw [← IsOpenImmersion.lift_fac W.ι _ hf, eq, IsOpenImmersion.lift_fac]

variable (f : X ⟶ Y) [IsDominant f]

/-- The generic point of `X` maps to the pullback of the normalization of
`Y`. This pullback is integral over `X`, so relative normalization gives
the desired lift. No finiteness hypothesis is needed to construct it. -/
def normalLift : normalVariety X ⟶ normalVariety Y :=
  (varietyGeneric X).normalizationDesc
    (pullback.lift (varietyGeneric X) (Spec.map (functionFieldHom f) ≫ normalGeneric Y)
      (by rw [Category.assoc, normalGeneric_normalMap, varietyGeneric_naturality]))
    (pullback.fst f (normalMap Y)) (pullback.lift_fst ..).symm ≫ pullback.snd _ _

@[reassoc (attr := simp)]
lemma normalLift_normalMap : normalLift f ≫ normalMap Y = normalMap X ≫ f := by
  rw [normalLift, Category.assoc, ← pullback.condition, Scheme.Hom.normalizationDesc_comp_assoc]

@[reassoc (attr := simp)]
lemma normalGeneric_normalLift : normalGeneric X ≫ normalLift f =
    Spec.map (functionFieldHom f) ≫ normalGeneric Y := by
  rw [normalLift, normalGeneric, Scheme.Hom.toNormalization_normalizationDesc_assoc,
    pullback.lift_snd]

instance normalLift_dominant : IsDominant (normalLift f) := by
  have : Subsingleton (Spec Y.functionField) := inferInstanceAs
    (Subsingleton (Spec (CommRingCat.of Y.functionField)))
  have : Surjective (Spec.map (functionFieldHom f)) :=
    ⟨Function.surjective_to_subsingleton _⟩
  have : IsDominant (normalGeneric X ≫ normalLift f) := by
    rw [normalGeneric_normalLift]; infer_instance
  exact IsDominant.of_comp (normalGeneric X) _

instance normalLift_finite [IsFinite f] [IsFinite (normalMap X)] : IsFinite (normalLift f) := by
  have : IsFinite (normalLift f ≫ normalMap Y) := by rw [normalLift_normalMap]; infer_instance
  exact IsFinite.of_comp _ (normalMap Y)

@[simp]
theorem normalLift_degree : degree (normalLift f) = degree f := by
  have e : degree (normalLift f ≫ normalMap Y) = degree (normalMap X ≫ f) := by
    congr 1
    exact normalLift_normalMap f
  simpa only [degree_comp, normalMap_degree, one_mul, mul_one] using e

/-- The lift is unique among all morphisms over `f`, even without assuming
dominance or finiteness of the competing lift. -/
theorem normalLift_unique [IsFinite (normalMap Y)] (g : normalVariety X ⟶ normalVariety Y)
    (hg : g ≫ normalMap Y = normalMap X ≫ f) : g = normalLift f :=
  (normalMap_ext ((normalLift_normalMap f).trans hg.symm)).symm

/-- Universal property for maps from any integral normal source. -/
theorem normalMap_universal [IsFinite (normalMap Y)]
    (hn : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) :
    ∃! g : X ⟶ normalVariety Y, g ≫ normalMap Y = f := by
  have := normalMap_isIso X hn
  let g := inv (normalMap X) ≫ normalLift f
  have hg : g ≫ normalMap Y = f := by
    rw [show g = _ from rfl, Category.assoc, normalLift_normalMap, IsIso.inv_hom_id_assoc]
  have : IsDominant (g ≫ normalMap Y) := by rw [hg]; infer_instance
  exact ⟨g, hg, fun g' hg' ↦ (normalMap_ext (hg.trans hg'.symm)).symm⟩

@[simp]
lemma normalLift_id : normalLift (𝟙 X) = 𝟙 (normalVariety X) := by
  apply ext_of_isDominant_of_isSeparated (normalMap X) _ (normalGeneric X)
  · rw [normalGeneric_normalLift, functionFieldHom_id, Spec.map_id, Category.id_comp,
      Category.comp_id]
  · rw [normalLift_normalMap, Category.comp_id, Category.id_comp]

lemma normalLift_comp (g : Y ⟶ Z) [IsDominant g] :
    normalLift (f ≫ g) = normalLift f ≫ normalLift g := by
  apply ext_of_isDominant_of_isSeparated (normalMap Z) _ (normalGeneric X)
  · rw [normalGeneric_normalLift, functionFieldHom_comp, Spec.map_comp_assoc,
      normalGeneric_normalLift_assoc, normalGeneric_normalLift]
  · rw [normalLift_normalMap, Category.assoc, normalLift_normalMap, normalLift_normalMap_assoc]

lemma normalLift_commute (a b : End X) [IsDominant a] [IsDominant b]
    (h : a ≫ b = b ≫ a) : normalLift a ≫ normalLift b = normalLift b ≫ normalLift a := by
  rw [← normalLift_comp, ← normalLift_comp]
  congr 1

lemma normalLift_pow (a : End X) [IsDominant a] (n : ℕ) :
    normalLift (a ^ n) = End.of (normalLift a) ^ n := by
  induction n with
  | zero => simp only [pow_zero, End.one_def, normalLift_id]
  | succ n ih => simp only [pow_succ, End.mul_def, normalLift_comp, ih]

/-- In characteristic zero a finite dominant map of varieties has a unique
lift, and this lift is finite dominant of the same degree. -/
theorem normalLift_of_finite [IsFinite f] {k : Type} [Field k] [CharZero k]
    (π : Y ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType π] :
    IsFinite (normalLift f) ∧ IsDominant (normalLift f) ∧ degree (normalLift f) = degree f ∧
      normalLift f ≫ normalMap Y = normalMap X ≫ f ∧
      ∀ g : normalVariety X ⟶ normalVariety Y, g ≫ normalMap Y = normalMap X ≫ f →
        g = normalLift f := by
  have := normalMap_finite X (f ≫ π)
  have := normalMap_finite Y π
  exact ⟨inferInstance, inferInstance, normalLift_degree f, normalLift_normalMap f,
    normalLift_unique f⟩

end TorsionFields.Geometry.VerticalBranch

#print axioms TorsionFields.Geometry.VerticalBranch.normalLift_of_finite
#print axioms TorsionFields.Geometry.VerticalBranch.normalMap_universal
#print axioms TorsionFields.Geometry.VerticalBranch.normalLift_commute
#print axioms TorsionFields.Geometry.VerticalBranch.normalLift_pow
