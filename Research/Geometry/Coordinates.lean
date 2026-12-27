import Research.Geometry.Comparison

noncomputable section
namespace TorsionFields.Geometry.Model
open AlgebraicGeometry CategoryTheory NumberField IntermediateField

variable {K : Type} [Field K] [NumberField K] (Y : Model K)
variable {F E L : Type} [Field F] [Field E] [Field L] [Algebra K F] [Algebra K E] [Algebra K L]

lemma change_comp (i : F →ₐ[K] E) (j : E →ₐ[K] L) (P : Y.Pt F) :
    Y.change (j.comp i) P = Y.change j (Y.change i P) := by
  apply Subtype.ext
  exact Spec.map_comp_assoc (CommRingCat.ofHom i.toRingHom) (CommRingCat.ofHom j.toRingHom) P.val

@[simp] lemma change_id (P : Y.Pt F) : Y.change (AlgHom.id K F) P = P := by
  apply Subtype.ext
  change Spec.map (𝟙 (CommRingCat.of F)) ≫ P.val = P.val
  rw [Spec.map_id,Category.id_comp]

lemma change_injective (i : F →ₐ[K] E) : Function.Injective (Y.change i) := by
  have := Flat.epi_of_flat_of_surjective (Spec.map (CommRingCat.ofHom i.toRingHom))
  intro P Q e
  exact Subtype.ext ((cancel_epi (Spec.map (CommRingCat.ofHom i.toRingHom))).mp
    (congrArg Subtype.val e))

lemma exists_affine_nhds (P : Y.Pt F) :
    ∃ U : Y.X.Opens, IsAffineOpen U ∧ ⊤ ≤ P.val ⁻¹ᵁ U := by
  let x : Spec (CommRingCat.of F) := default
  obtain ⟨U,hU,hx,-⟩ := exists_isAffineOpen_mem_and_subset (show P.val x ∈ (⊤ : Y.X.Opens) from trivial)
  refine ⟨U,hU,?_⟩
  intro y _
  rw [Subsingleton.elim y x]
  exact hx

/-- Evaluation of a regular function on any open containing the point. -/
def evalAt (P : Y.Pt F) (U : Y.X.Opens) (h : ⊤ ≤ P.val ⁻¹ᵁ U) : Γ(Y.X,U) →+* F :=
  (P.val.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (CommRingCat.of F)).hom).hom

lemma evalAt_congr {P Q : Y.Pt F} (e : P = Q) {U : Y.X.Opens}
    {hP : ⊤ ≤ P.val ⁻¹ᵁ U} {hQ : ⊤ ≤ Q.val ⁻¹ᵁ U} : Y.evalAt P U hP = Y.evalAt Q U hQ := by
  subst Q
  rfl

lemma change_preimage_iff (i : F →ₐ[K] E) (P : Y.Pt F) (U : Y.X.Opens) :
    ⊤ ≤ (Y.change i P).val ⁻¹ᵁ U ↔ ⊤ ≤ P.val ⁻¹ᵁ U := by
  let f := Spec.map (CommRingCat.ofHom i.toRingHom)
  constructor
  · intro h x _
    obtain ⟨y,rfl⟩ := (surjective_iff f).mp inferInstance x
    exact h (show y ∈ (⊤ : (Spec (CommRingCat.of E)).Opens) from trivial)
  · intro h
    exact f.preimage_mono h

lemma evalAt_change (i : F →ₐ[K] E) (P : Y.Pt F) (U : Y.X.Opens) (h : ⊤ ≤ P.val ⁻¹ᵁ U)
    (s : Γ(Y.X,U)) :
    Y.evalAt (Y.change i P) U ((Y.change_preimage_iff i P U).mpr h) s = i (Y.evalAt P U h s) := by
  let f := CommRingCat.ofHom i.toRingHom
  have he : (Y.change i P).val.appLE U ⊤ ((Y.change_preimage_iff i P U).mpr h) =
      P.val.appLE U ⊤ h ≫ (Spec.map f).appTop := by
    rw [Scheme.Hom.appTop,Scheme.Hom.app_eq_appLE]
    exact (Scheme.Hom.appLE_comp_appLE (Spec.map f) P.val U ⊤ ⊤ h le_rfl).symm
  unfold evalAt
  rw [he,Category.assoc,Scheme.ΓSpecIso_naturality]
  rfl

lemma specMap_evalAt_fromSpec (P : Y.Pt F) {U : Y.X.Opens} (hU : IsAffineOpen U)
    (h : ⊤ ≤ P.val ⁻¹ᵁ U) :
    Spec.map (CommRingCat.ofHom (Y.evalAt P U h)) ≫ hU.fromSpec = P.val := by
  rw [evalAt,CommRingCat.ofHom_hom,Spec.map_comp_assoc,
    IsAffineOpen.SpecMap_appLE_fromSpec P.val hU (isAffineOpen_top _) h,
    IsAffineOpen.fromSpec_top,← Scheme.isoSpec_Spec_hom,Iso.hom_inv_id_assoc]

variable [Algebra K ℂ]

lemma pointField_change_le (i : F →ₐ[K] ℂ) (P : Y.Pt F) :
    Y.pointField (Y.change i P) ≤ i.fieldRange := by
  apply adjoin_le_iff.mpr
  rintro _ ⟨U,h,s,rfl⟩
  have h' := (Y.change_preimage_iff i P U).mp h
  exact AlgHom.mem_fieldRange.mpr ⟨Y.evalAt P U h' s,(Y.evalAt_change i P U h' s).symm⟩

/-- It suffices to descend the evaluations on a single affine neighbourhood. -/
lemma descends_of_evalAt (P : Y.Pt ℂ) (M : IntermediateField K ℂ) {U : Y.X.Opens}
    (hU : IsAffineOpen U) (h : ⊤ ≤ P.val ⁻¹ᵁ U) (hm : ∀ s, Y.evalAt P U h s ∈ M) :
    Y.Descends P M := by
  let f := (Y.evalAt P U h).codRestrict M hm
  let Q := Spec.map (CommRingCat.ofHom f) ≫ hU.fromSpec
  let j := Spec.map (CommRingCat.ofHom M.val.toRingHom)
  have hQ : j ≫ Q = P.val := by
    unfold Q j
    rw [← Spec.map_comp_assoc]
    exact Y.specMap_evalAt_fromSpec P hU h
  have := Flat.epi_of_flat_of_surjective j
  refine ⟨⟨Q,(cancel_epi j).mp ?_⟩,Subtype.ext hQ⟩
  rw [← Category.assoc,hQ,P.property]
  unfold j genericMap
  rw [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ => (M.val.commutes _).symm))

theorem descends_iff (P : Y.Pt ℂ) (M : IntermediateField K ℂ) :
    Y.Descends P M ↔ Y.pointField P ≤ M := by
  constructor
  · rintro ⟨Q,rfl⟩
    exact (Y.pointField_change_le M.val Q).trans_eq M.fieldRange_val
  · intro hM
    obtain ⟨U,hU,h⟩ := Y.exists_affine_nhds P
    exact Y.descends_of_evalAt P M hU h fun s => hM (subset_adjoin K (Y.coords P) ⟨U,h,s,rfl⟩)

theorem pointField_eq_adjoin (P : Y.Pt ℂ) {U : Y.X.Opens} (hU : IsAffineOpen U)
    (h : ⊤ ≤ P.val ⁻¹ᵁ U) : Y.pointField P = adjoin K (Set.range (Y.evalAt P U h)) := by
  apply le_antisymm
  · exact (Y.descends_iff P _).mp (Y.descends_of_evalAt P _ hU h fun s =>
      subset_adjoin K _ ⟨s,rfl⟩)
  · apply adjoin_le_iff.mpr
    rintro _ ⟨s,rfl⟩
    exact subset_adjoin K (Y.coords P) ⟨U,h,s,rfl⟩

lemma descends_pointField (P : Y.Pt ℂ) : Y.Descends P (Y.pointField P) :=
  (Y.descends_iff P _).mpr le_rfl

theorem defined_iff (P : Y.Pt ℂ) : Y.Defined P ↔ FiniteDimensional K (Y.pointField P) := by
  constructor
  · rintro ⟨M,hM,h⟩
    have he := (Y.descends_iff P M).mp h
    exact FiniteDimensional.of_injective (inclusion he).toLinearMap (inclusion_injective he)
  · exact fun h => ⟨_,h,Y.descends_pointField P⟩

theorem pointField_act_le (a : Id K) (P : Y.Pt ℂ) :
    Y.pointField (Y.act a P) ≤ Y.pointField P := by
  obtain ⟨Q,hQ⟩ := Y.descends_pointField P
  apply (Y.descends_iff _ _).mp
  exact ⟨Y.act a Q,by rw [Y.change_act,hQ]⟩

theorem change_eq_change_iff (i j : ℂ →ₐ[K] F) (P : Y.Pt ℂ) :
    Y.change i P = Y.change j P ↔ ∀ z ∈ Y.pointField P, i z = j z := by
  constructor
  · intro e z hz
    have H : i.comp (Y.pointField P).val = j.comp (Y.pointField P).val := by
      apply adjoin_algHom_ext
      rintro _ ⟨U,h,s,rfl⟩
      change i (Y.evalAt P U h s) = j (Y.evalAt P U h s)
      rw [← Y.evalAt_change i,← Y.evalAt_change j]
      exact DFunLike.congr_fun (Y.evalAt_congr e) s
    exact DFunLike.congr_fun H ⟨z,hz⟩
  · intro h
    obtain ⟨Q,hQ⟩ := Y.descends_pointField P
    have H : i.comp (Y.pointField P).val = j.comp (Y.pointField P).val :=
      AlgHom.ext fun z => h z z.property
    rw [← hQ,← Y.change_comp,← Y.change_comp,H]

theorem change_eq_iff (σ : Gal(ℂ/K)) (P : Y.Pt ℂ) :
    Y.change σ.toAlgHom P = P ↔ ∀ z ∈ Y.pointField P, σ z = z := by
  have h := Y.change_eq_change_iff σ.toAlgHom (AlgHom.id K ℂ) P
  rw [Y.change_id] at h
  exact h

end TorsionFields.Geometry.Model

#print axioms TorsionFields.Geometry.Model.descends_iff
#print axioms TorsionFields.Geometry.Model.defined_iff
#print axioms TorsionFields.Geometry.Model.pointField_act_le
#print axioms TorsionFields.Geometry.Model.change_eq_iff
