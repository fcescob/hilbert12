import Research.Geometry.Periodic

noncomputable section
namespace TorsionFields.Geometry.Model
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField IntermediateField
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

section Schemes
variable {X Y S T : Scheme.{0}}

private lemma desc_of_local_source {P : MorphismProperty Scheme.{0}} [IsZariskiLocalAtSource P]
    {f : X ⟶ S} {g : Y ⟶ S} (hf : P f) (hg : P g) : P (coprod.desc f g) := by
  refine IsZariskiLocalAtSource.of_openCover (coprodOpenCover.{0,0} X Y) ?_
  rintro (⟨⟨⟩⟩ | ⟨⟨⟩⟩)
  · change P (coprod.inl ≫ coprod.desc f g)
    rwa [coprod.inl_desc]
  · change P (coprod.inr ≫ coprod.desc f g)
    rwa [coprod.inr_desc]

-- The fold S ⨿ S → S is finite. This handles properties, notably separatedness,
-- that cannot be checked on an arbitrary open cover of the source.
private lemma desc_of_local_target {P : MorphismProperty Scheme.{0}} [IsZariskiLocalAtTarget P]
    [P.IsStableUnderComposition] {f : X ⟶ S} {g : Y ⟶ S} (hf : P f) (hg : P g)
    (fold : P (coprod.desc (𝟙 S) (𝟙 S))) : P (coprod.desc f g) := by
  have h := P.comp_mem _ _ (IsZariskiLocalAtTarget.coprodMap f g hf hg) fold
  simpa only [coprod.map_desc, Category.comp_id] using h

-- A closed part of an affine test scheme is Spec of a quotient. The given
-- power endomorphism descends to it, without any condition on the test ring.
omit [NumberField K]

private lemma frobenius_closed {π : X ⟶ Base K} {ψ : X ⟶ X} {v : Place K}
    (hv : FrobeniusAt π ψ v) {R : Type} [CommRing R]
    (i : 𝓞 K →+* R) (hi : v.asIdeal ≤ RingHom.ker i)
    (F : R →+* R) (hF : ∀ x, F x = x ^ norm v)
    (p : T ⟶ Spec (CommRingCat.of R)) [IsClosedImmersion p]
    (Q : T ⟶ X) (hQ : Q ≫ π = p ≫ Spec.map (CommRingCat.ofHom i))
    (j : X ⟶ S) (P : Spec (CommRingCat.of R) ⟶ S) (hj : Q ≫ j = p ≫ P) :
    Q ≫ ψ ≫ j = p ≫ Spec.map (CommRingCat.ofHom F) ≫ P := by
  obtain ⟨I, e, hp⟩ := IsClosedImmersion.Spec_iff.mp (inferInstance : IsClosedImmersion p)
  let q : R →+* R ⧸ I := Ideal.Quotient.mk I
  have hq : e.inv ≫ p = Spec.map (CommRingCat.ofHom q) := by
    rw [hp, e.inv_hom_id_assoc]
  have hker : ∀ x ∈ I, (q.comp F) x = 0 := by
    intro x hx
    have hx' : q x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
    rw [RingHom.comp_apply, hF, map_pow, hx', ← map_zero q, ← map_pow, ← hF, map_zero, map_zero]
  let G := Ideal.Quotient.lift I (q.comp F) hker
  have hG : ∀ x, G x = x ^ norm v := by
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    change q (F a) = q a ^ norm v
    rw [hF, map_pow]
  have hcomm : Spec.map (CommRingCat.ofHom G) ≫ Spec.map (CommRingCat.ofHom q) =
      Spec.map (CommRingCat.ofHom q) ≫ Spec.map (CommRingCat.ofHom F) := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    rfl
  have hi' : v.asIdeal ≤ RingHom.ker (q.comp i) := by
    intro x hx
    change q (i x) = 0
    rw [show i x = 0 from hi hx, map_zero]
  have hQ' : (e.inv ≫ Q) ≫ π = Spec.map (CommRingCat.ofHom (q.comp i)) := by
    rw [Category.assoc, hQ, ← Category.assoc, hq, ← Spec.map_comp]
    rfl
  rw [← cancel_epi e.inv, ← Category.assoc, ← Category.assoc e.inv p, hq,
    ← Category.assoc, hv _ _ hi' G hG _ hQ', Category.assoc, Category.assoc, hj,
    ← Category.assoc e.inv p, hq, ← Category.assoc, hcomm, Category.assoc]

private lemma frobenius_on_piece {π : X ⟶ Base K} {ψ : X ⟶ X} {v : Place K}
    (hv : FrobeniusAt π ψ v) {ρ : S ⟶ Base K} {φ : S ⟶ S}
    (j : X ⟶ S) [IsClosedImmersion j] (hj : j ≫ ρ = π) (hψ : j ≫ φ = ψ ≫ j)
    {R : Type} [CommRing R] (i : 𝓞 K →+* R) (hi : v.asIdeal ≤ RingHom.ker i)
    (F : R →+* R) (hF : ∀ x, F x = x ^ norm v)
    (P : Spec (CommRingCat.of R) ⟶ S) (hP : P ≫ ρ = Spec.map (CommRingCat.ofHom i)) :
    pullback.fst P j ≫ P ≫ φ = pullback.fst P j ≫ Spec.map (CommRingCat.ofHom F) ≫ P := by
  rw [pullback.condition_assoc, hψ]
  refine frobenius_closed hv i hi F hF _ _ ?_ j P pullback.condition.symm
  rw [← hj, ← pullback.condition_assoc, hP]

private lemma frobenius_desc {f : X ⟶ Base K} {g : Y ⟶ Base K} {v : Place K}
    {ψ : X ⟶ X} {φ : Y ⟶ Y} (hf : FrobeniusAt f ψ v) (hg : FrobeniusAt g φ v) :
    FrobeniusAt (coprod.desc f g) (coprod.map ψ φ) v := by
  intro R _ i hi F hF P hP
  refine Scheme.Cover.hom_ext ((coprodOpenCover.{0,0} X Y).pullback₁ P) _ _ ?_
  rintro (⟨⟨⟩⟩ | ⟨⟨⟩⟩)
  · have : IsClosedImmersion (coprod.inl : X ⟶ X ⨿ Y) := by
      apply IsClosedImmersion.of_isPreimmersion
      rw [(isCompl_range_inl_inr X Y).eq_compl]
      exact (coprod.inr : Y ⟶ X ⨿ Y).isOpenEmbedding.isOpen_range.isClosed_compl
    exact frobenius_on_piece hf coprod.inl (coprod.inl_desc f g) (coprod.inl_map ψ φ)
      i hi F hF P hP
  · have : IsClosedImmersion (coprod.inr : Y ⟶ X ⨿ Y) := by
      apply IsClosedImmersion.of_isPreimmersion
      rw [(isCompl_range_inl_inr X Y).symm.eq_compl]
      exact (coprod.inl : X ⟶ X ⨿ Y).isOpenEmbedding.isOpen_range.isClosed_compl
    exact frobenius_on_piece hg coprod.inr (coprod.inr_desc f g) (coprod.inr_map ψ φ)
      i hi F hF P hP

private lemma dim_open_cover (i : X ⟶ S) (j : Y ⟶ S) [IsOpenImmersion i] [IsOpenImmersion j]
    (hc : ∀ x : S, x ∈ Set.range i ∨ x ∈ Set.range j) :
    topologicalKrullDim S = max (topologicalKrullDim X) (topologicalKrullDim Y) := by
  refine le_antisymm ?_ (max_le i.isOpenEmbedding.isInducing.topologicalKrullDim_le
    j.isOpenEmbedding.isInducing.topologicalKrullDim_le)
  simp only [topologicalKrullDim, Order.krullDim_eq_of_orderIso irreducibleSetEquivPoints]
  rw [Order.krullDim_eq_iSup_coheight]
  refine iSup_le fun x ↦ ?_
  rcases hc x with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · rw [i.isOpenEmbedding.coheight_eq]
    exact le_max_of_le_left (Order.coheight_le_krullDim x)
  · rw [j.isOpenEmbedding.coheight_eq]
    exact le_max_of_le_right (Order.coheight_le_krullDim x)

private lemma dim_pullback_piece {U : Scheme.{0}} (f : X ⟶ S) (g : T ⟶ S) (j : U ⟶ X) :
    topologicalKrullDim (pullback (pullback.fst f g) j : Scheme.{0}) =
      topologicalKrullDim (pullback (j ≫ f) g : Scheme.{0}) := by
  let e := ((IsPullback.of_hasPullback (pullback.fst f g) j).flip.paste_vert
    (IsPullback.of_hasPullback f g)).isoPullback
  exact le_antisymm e.hom.isOpenEmbedding.isInducing.topologicalKrullDim_le
    e.inv.isOpenEmbedding.isInducing.topologicalKrullDim_le

private lemma dim_pullback_desc (f : X ⟶ S) (g : Y ⟶ S) (t : T ⟶ S) :
    topologicalKrullDim (pullback (coprod.desc f g) t : Scheme.{0}) =
      max (topologicalKrullDim (pullback f t : Scheme.{0}))
        (topologicalKrullDim (pullback g t : Scheme.{0})) := by
  let p := pullback.fst (coprod.desc f g) t
  have hc (x : (pullback (coprod.desc f g) t : Scheme.{0})) :
      x ∈ Set.range (pullback.fst p coprod.inl) ∨ x ∈ Set.range (pullback.fst p coprod.inr) := by
    rw [IsOpenImmersion.range_pullbackFst, IsOpenImmersion.range_pullbackFst]
    change p x ∈ Set.range (coprod.inl : X ⟶ X ⨿ Y) ∨ p x ∈ Set.range (coprod.inr : Y ⟶ X ⨿ Y)
    rw [(isCompl_range_inl_inr X Y).compl_eq.symm]
    exact Classical.em _
  rw [dim_open_cover _ _ hc, dim_pullback_piece, dim_pullback_piece, coprod.inl_desc,
    coprod.inr_desc]

end Schemes

variable (Y Z : Model K)

set_option backward.isDefEq.respectTransparency.types false in
/-- The scheme-theoretic disjoint union with componentwise ideal action. -/
def coproduct : Model K where
  X := Y.X ⨿ Z.X
  π := coprod.desc Y.π Z.π
  flat := desc_of_local_source (P := @Flat) Y.flat Z.flat
  separated := desc_of_local_target (P := @IsSeparated) Y.separated Z.separated inferInstance
  finiteType := desc_of_local_source (P := @LocallyOfFiniteType) Y.finiteType Z.finiteType
  qc := desc_of_local_target (P := @QuasiCompact) Y.qc Z.qc inferInstance
  ψ a := coprod.map (Y.ψ a) (Z.ψ a)
  «over» a := by rw [coprod.map_desc, Y.over, Z.over]
  one := by simp [Y.one, Z.one]
  mul a b := by rw [Y.mul, Z.mul, coprod.map_map]
  frobenius v := frobenius_desc (Y.frobenius v) (Z.frobenius v)

instance coproduct_isProper [IsProper Y.π] [IsProper Z.π] : IsProper (Y.coproduct Z).π :=
  desc_of_local_target (P := @IsProper) (f := Y.π) (g := Z.π) inferInstance inferInstance inferInstance

theorem dim_coproduct : (Y.coproduct Z).dim = max Y.dim Z.dim :=
  dim_pullback_desc Y.π Z.π (genericMap K K)

private structure Component (V W : Model K) where
  ι : V.X ⟶ W.X
  [openImmersion : IsOpenImmersion ι]
  «over» : ι ≫ W.π = V.π
  equivariant : ∀ a, ι ≫ W.ψ a = V.ψ a ≫ ι

attribute [local instance] Component.openImmersion

namespace Component
variable {V W : Model K} (j : Component V W) {F E : Type} [Field F] [Field E]
  [Algebra K F] [Algebra K E]

private def push (P : V.Pt F) : W.Pt F :=
  ⟨P.val ≫ j.ι, by rw [Category.assoc, j.over, P.property]⟩

private lemma injective : Function.Injective (j.push (F := F)) := by
  intro P Q h
  exact Subtype.ext ((cancel_mono j.ι).mp (congrArg Subtype.val h))

private lemma exists_push (P : W.Pt F) (x : Spec (CommRingCat.of F))
    (hx : P.val x ∈ Set.range j.ι) : ∃ Q : V.Pt F, j.push Q = P := by
  have h : Set.range P.val ⊆ Set.range j.ι := by
    rintro _ ⟨y, rfl⟩
    rwa [Subsingleton.elim y x]
  refine ⟨⟨IsOpenImmersion.lift j.ι P.val h, ?_⟩, Subtype.ext (IsOpenImmersion.lift_fac ..)⟩
  rw [← j.over, IsOpenImmersion.lift_fac_assoc, P.property]

private lemma push_act (a : Id K) (P : V.Pt F) : j.push (V.act a P) = W.act a (j.push P) := by
  apply Subtype.ext
  simp only [push, act, Category.assoc, j.equivariant]

private lemma push_change (i : F →ₐ[K] E) (P : V.Pt F) :
    j.push (V.change i P) = W.change i (j.push P) := by
  exact Subtype.ext (Category.assoc ..)

variable [Algebra K ℂ]

private lemma defined_push {P : V.Pt ℂ} (h : V.Defined P) : W.Defined (j.push P) := by
  obtain ⟨L, hL, Q, rfl⟩ := h
  exact ⟨L, hL, j.push Q, (j.push_change _ _).symm⟩

private lemma pointField_push (P : V.Pt ℂ) : W.pointField (j.push P) = V.pointField P := by
  unfold pointField
  congr 1
  ext z
  constructor
  · rintro ⟨U, h, s, rfl⟩
    refine ⟨j.ι ⁻¹ᵁ U, h, (j.ι.app U).hom s, ?_⟩
    simp only [push, Scheme.Hom.comp_appLE]
    rfl
  · rintro ⟨U, h, s, rfl⟩
    have he : U ≤ j.ι ⁻¹ᵁ j.ι ''ᵁ U := (j.ι.preimage_image_eq U).symm.le
    obtain ⟨t, ht⟩ := (ConcreteCategory.bijective_of_isIso (j.ι.appIso U).hom).2 s
    rw [Scheme.Hom.appIso_hom] at ht
    change (j.ι.appLE _ _ he).hom t = s at ht
    refine ⟨j.ι ''ᵁ U, h.trans (P.val.preimage_mono he), t, ?_⟩
    simp only [push]
    rw [← Scheme.Hom.appLE_comp_appLE P.val j.ι _ U ⊤ he h, ← ht]
    rfl

private lemma finiteOrbit_push (P : V.Pt ℂ) : W.FiniteOrbit (j.push P) ↔ V.FiniteOrbit P := by
  unfold FiniteOrbit
  simp_rw [← j.push_act]
  rw [← Function.comp_def j.push (fun a ↦ V.act a P), Set.range_comp]
  exact Set.finite_image_iff j.injective.injOn

private lemma periodic_push (P : V.Pt ℂ) : W.Periodic (j.push P) ↔ V.Periodic P := by
  simp only [Periodic, Period, ← j.push_act, j.injective.eq_iff]

private lemma fieldOf_le (p : V.Pt ℂ → Prop) (q : W.Pt ℂ → Prop)
    (h : ∀ P, q (j.push P) ↔ p P) : V.fieldOf p ≤ W.fieldOf q := by
  rw [V.fieldOf_le_iff]
  intro P hP hp
  rw [← j.pointField_push P]
  exact (W.fieldOf_le_iff q _).mp le_rfl _ (j.defined_push hP) ((h P).mpr hp)

end Component

private def leftComponent : Component Y (Y.coproduct Z) where
  ι := coprod.inl
  openImmersion := inferInstanceAs (IsOpenImmersion (coprod.inl : Y.X ⟶ Y.X ⨿ Z.X))
  «over» := coprod.inl_desc _ _
  equivariant _ := coprod.inl_map _ _

private def rightComponent : Component Z (Y.coproduct Z) where
  ι := coprod.inr
  openImmersion := inferInstanceAs (IsOpenImmersion (coprod.inr : Z.X ⟶ Y.X ⨿ Z.X))
  «over» := coprod.inr_desc _ _
  equivariant _ := coprod.inr_map _ _

private lemma pt_coproduct {F : Type} [Field F] [Algebra K F] (P : (Y.coproduct Z).Pt F) :
    (∃ Q : Y.Pt F, (leftComponent Y Z).push Q = P) ∨
    (∃ Q : Z.Pt F, (rightComponent Y Z).push Q = P) := by
  let x : Spec (CommRingCat.of F) := Classical.arbitrary _
  obtain ⟨y | z, h⟩ := (coprodMk Y.X Z.X).surjective (P.val x)
  · exact Or.inl ((leftComponent Y Z).exists_push P x ⟨y, (coprodMk_inl ..).symm.trans h⟩)
  · exact Or.inr ((rightComponent Y Z).exists_push P x ⟨z, (coprodMk_inr ..).symm.trans h⟩)

variable [Algebra K ℂ]

private lemma fieldOf_coproduct (p : Y.Pt ℂ → Prop) (q : Z.Pt ℂ → Prop)
    (r : (Y.coproduct Z).Pt ℂ → Prop)
    (hl : ∀ P, r ((leftComponent Y Z).push P) ↔ p P)
    (hr : ∀ P, r ((rightComponent Y Z).push P) ↔ q P) :
    (Y.coproduct Z).fieldOf r = Y.fieldOf p ⊔ Z.fieldOf q := by
  refine le_antisymm ?_ (sup_le ((leftComponent Y Z).fieldOf_le _ _ hl)
    ((rightComponent Y Z).fieldOf_le _ _ hr))
  rw [fieldOf_le_iff]
  rintro _ ⟨L, hL, Q, rfl⟩ h
  rcases pt_coproduct Y Z Q with ⟨P, rfl⟩ | ⟨P, rfl⟩
  · rw [← Component.push_change] at h ⊢
    rw [Component.pointField_push]
    exact le_sup_of_le_left ((Y.fieldOf_le_iff p _).mp le_rfl _ ⟨L, hL, P, rfl⟩ ((hl _).mp h))
  · rw [← Component.push_change] at h ⊢
    rw [Component.pointField_push]
    exact le_sup_of_le_right ((Z.fieldOf_le_iff q _).mp le_rfl _ ⟨L, hL, P, rfl⟩ ((hr _).mp h))

theorem finiteField_coproduct : (Y.coproduct Z).finiteField = Y.finiteField ⊔ Z.finiteField :=
  fieldOf_coproduct Y Z _ _ _ (leftComponent Y Z).finiteOrbit_push
    (rightComponent Y Z).finiteOrbit_push

theorem periodicField_coproduct :
    (Y.coproduct Z).periodicField = Y.periodicField ⊔ Z.periodicField :=
  fieldOf_coproduct Y Z _ _ _ (leftComponent Y Z).periodic_push (rightComponent Y Z).periodic_push

theorem exists_proper_coproduct [IsProper Y.π] [IsProper Z.π] :
    ∃ W : Model K, IsProper W.π ∧ W.dim = max Y.dim Z.dim ∧
      W.finiteField = Y.finiteField ⊔ Z.finiteField ∧
      W.periodicField = Y.periodicField ⊔ Z.periodicField :=
  ⟨Y.coproduct Z, inferInstance, Y.dim_coproduct Z, Y.finiteField_coproduct Z,
    Y.periodicField_coproduct Z⟩

end TorsionFields.Geometry.Model

#print axioms TorsionFields.Geometry.Model.exists_proper_coproduct
