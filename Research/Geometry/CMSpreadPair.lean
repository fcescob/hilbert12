/-
Copyright 2026 Anthropic, PBC. Released under the Apache License, Version 2.0.
Adapted from AxiomMath/erh-totally-real, Lib/Shimura/AbelianScheme/{CMIsogenyModel,
ArithmeticIsogenyQuotient}.lean. Both integral models are fixed here; the two
embeddings of their coefficient field need not agree.
-/
import Research.Geometry.CMNeron

/-! Simultaneous specialization of two order-linear maps on prescribed models. -/
noncomputable section
namespace TorsionFields.Geometry.CMModel
open AlgebraicGeometry CategoryTheory Limits New New.ModelDescent NumberField
set_option maxHeartbeats 1500000

/-- A factorization of multiplication by the same `m` in both directions. -/
def HasLinearPair (O : Type) [Ring O] (m : ℕ) {S : Scheme.{0}} (A B : Over S)
    [AddObj A] [ModuleObj O A] [AddObj B] [ModuleObj O B] : Prop :=
  ∃ (f : A ⟶ B) (g : B ⟶ A), IsLinear (R := O) f ∧ IsLinear (R := O) g ∧
    f ≫ g = m • 𝟙 A ∧ g ≫ f = m • 𝟙 B

variable {O : Type} [Ring O] {m : ℕ}

/-- Pull a pair back to any two marked fibres, including a non-flat specialization. -/
theorem HasLinearPair.baseChange {S T : Scheme.{0}} {b : T ⟶ S}
    {A B : Over S} [AddObj A] [ModuleObj O A] [AddObj B] [ModuleObj O B]
    {X Y : Over T} [AddObj X] [ModuleObj O X] [AddObj Y] [ModuleObj O Y]
    {u : (Over.map b).obj X ⟶ A} {v : (Over.map b).obj Y ⟶ B}
    (h : HasLinearPair O m A B) (hu : IsGroupBaseChange (R := O) b u)
    (hv : IsGroupBaseChange (R := O) b v) : HasLinearPair O m X Y := by
  obtain ⟨a, d, _, _, ad, da⟩ := h
  obtain ⟨q, hq, lq, _⟩ := hu.exists_hom_baseChange hv (𝟙 _) a
  obtain ⟨r, hr, lr, _⟩ := hv.exists_hom_baseChange hu (𝟙 _) d
  have idX : hu.pointEquiv (𝟙 X) = u := by change (Over.map b).map (𝟙 X) ≫ u = u; simp
  have idY : hv.pointEquiv (𝟙 Y) = v := by change (Over.map b).map (𝟙 Y) ≫ v = v; simp
  have eqQ : hv.pointEquiv q = u ≫ a := by
    simpa only [Category.id_comp, NatTrans.id_app, idX] using hq (𝟙 X)
  have eqR : hu.pointEquiv r = v ≫ d := by
    simpa only [Category.id_comp, NatTrans.id_app, idY] using hr (𝟙 Y)
  refine ⟨q, r, lq, lr, hu.pointEquiv.injective ?_, hv.pointEquiv.injective ?_⟩
  · rw [hr, NatTrans.id_app, Category.id_comp, eqQ, Category.assoc, ad]
    exact Over.OverMorphism.ext (hu.nsmul_id_comp m).symm
  · rw [hq, NatTrans.id_app, Category.id_comp, eqR, Category.assoc, da]
    exact Over.OverMorphism.ext (hv.nsmul_id_comp m).symm

/-- Schematic density detects each of the two identities, both over a coefficient
ring in `ℂ` and in the extension from a number field to its ring of integers. -/
private theorem composite_multiple {S T : Scheme.{0}} {b : T ⟶ S}
    [IsSchemeTheoreticallyDominant b] [QuasiCompact b]
    {A B : Over S} [IsAbelianScheme A] [ModuleObj O A]
    {X Y : Over T} [AddObj X] [ModuleObj O X]
    {u : (Over.map b).obj X ⟶ A} {v : (Over.map b).obj Y ⟶ B}
    (hu : IsGroupBaseChange (R := O) b u) {f : X ⟶ Y} {g : Y ⟶ X} {a : A ⟶ B} {d : B ⟶ A}
    (ef : u ≫ a = (Over.map b).map f ≫ v) (eg : v ≫ d = (Over.map b).map g ≫ u)
    (fg : f ≫ g = m • 𝟙 X) : a ≫ d = m • 𝟙 A := by
  have : IsSchemeTheoreticallyDominant u.left := .of_isPullback hu.isPullback.flip
  have eq : u ≫ a ≫ d = u ≫ (m • 𝟙 A) := by
    rw [← Category.assoc, ef, Category.assoc, eg, ← Category.assoc, ← Functor.map_comp, fg]
    exact Over.OverMorphism.ext (hu.nsmul_id_comp m)
  exact Over.OverMorphism.ext (hom_ext_of_dominant A.hom ((a ≫ d).w.trans (m • 𝟙 A).w.symm)
    u.left (congrArg CommaMorphism.left eq))

section Coefficients
variable {D K : Type} [CommRing D] [Field K] [Algebra K ℂ] {a b : D →+* K}
  {A B : Over (Spec (.of D))} [IsAbelianScheme A] [ModuleObj O A]
  [IsAbelianScheme B] [ModuleObj O B]
  {X Y : Over (Spec (.of ℂ))} [AddObj X] [ModuleObj O X] [AddObj Y] [ModuleObj O Y]
  {p : (Over.map (specMap ((algebraMap K ℂ).comp a))).obj X ⟶ A}
  {q : (Over.map (specMap ((algebraMap K ℂ).comp b))).obj Y ⟶ B}

/-- A finite list works for any common intermediate coefficient algebra containing it. -/
private theorem map_coefficients (hp : IsGroupBaseChange (R := O) _ p)
    (f : X ⟶ Y) [IsLinear (R := O) f] :
    ∃ s : Finset ℂ, ∀ (R : Subalgebra K ℂ), (∀ z ∈ s, z ∈ R) →
      let i := specMap R.val.toRingHom
      let α := specMap ((algebraMap K R).comp a)
      let β := specMap ((algebraMap K R).comp b)
      let H := (Over.pullback α).obj A
      let J := (Over.pullback β).obj B
      ∀ (u : (Over.map i).obj X ⟶ H) (v : (Over.map i).obj Y ⟶ J),
        IsGroupBaseChange (R := O) i u → IsGroupBaseChange (R := O) i v →
        u.left ≫ pullback.fst A.hom α = p.left → v.left ≫ pullback.fst B.hom β = q.left →
        ∃ g : H ⟶ J, IsLinear (R := O) g ∧ u ≫ g = (Over.map i).map f ≫ v := by
  obtain ⟨s, hs⟩ := comparison_map A B X p.left (f.left ≫ q.left) hp.isPullback
    (by rw [Category.assoc, q.w]; exact Over.w_assoc f _)
  refine ⟨s, fun R hmem u v hu hv up vp ↦ ?_⟩
  obtain ⟨g, eqn⟩ := hs R R.val.toRingHom ((algebraMap K R).comp a) ((algebraMap K R).comp b)
    Subtype.val_injective rfl rfl (fun z hz ↦ ⟨⟨z, hmem z hz⟩, rfl⟩) _ _ _ _ u.left (f.left ≫ v.left)
    (.of_hasPullback _ _) (.of_hasPullback _ _) up (by rw [Category.assoc, vp]) u.w
    (by rw [Category.assoc, v.w]; exact Over.w_assoc f _)
  have : IsSchemeTheoreticallyDominant (specMap R.val.toRingHom) :=
    isSchemeTheoreticallyDominant_specMap _ Subtype.val_injective
  have eqw : u ≫ g = (Over.map (specMap R.val.toRingHom)).map f ≫ v := Over.OverMorphism.ext eqn
  exact ⟨g, isLinear_of_fibre_map hu hv f g eqw, eqw⟩

/-- Spread both maps over one finite type algebra, without moving either model. -/
private theorem pair_coefficients (hp : IsGroupBaseChange (R := O) _ p)
    (hq : IsGroupBaseChange (R := O) _ q) (h : HasLinearPair O m X Y) :
    ∃ (R : Subalgebra K ℂ) (_ : Algebra.FiniteType K R), HasLinearPair O m
      ((Over.pullback (specMap ((algebraMap K R).comp a))).obj A)
      ((Over.pullback (specMap ((algebraMap K R).comp b))).obj B) := by
  classical
  obtain ⟨f, g, _, _, fg, gf⟩ := h
  obtain ⟨s, hs⟩ := map_coefficients (q := q) hp f
  obtain ⟨t, ht⟩ := map_coefficients (q := p) hq g
  let R := Algebra.adjoin K (↑(s ∪ t) : Set ℂ)
  let i := specMap R.val.toRingHom
  obtain ⟨u, hu, up⟩ := factor_linear_base_change i (specMap ((algebraMap K R).comp a))
    (spMap_comp_eq rfl) hp
  obtain ⟨v, hv, vq⟩ := factor_linear_base_change i (specMap ((algebraMap K R).comp b))
    (spMap_comp_eq rfl) hq
  obtain ⟨c, lc, ec⟩ := hs R (fun z hz ↦ Algebra.subset_adjoin (Finset.mem_union_left _ hz))
    u v hu hv up vq
  obtain ⟨d, ld, ed⟩ := ht R (fun z hz ↦ Algebra.subset_adjoin (Finset.mem_union_right _ hz))
    v u hv hu vq up
  have : IsSchemeTheoreticallyDominant i :=
    isSchemeTheoreticallyDominant_specMap _ Subtype.val_injective
  exact ⟨R, Algebra.FiniteType.adjoin_of_finite (s ∪ t).finite_toSet, c, d, lc, ld,
    composite_multiple hu ec ed fg, composite_multiple hv ed ec gf⟩

/-- A closed point on the generic coefficient space has finite residue field over `K`. -/
private theorem finite_specialization (R : Subalgebra K ℂ) [Algebra.FiniteType K R] :
    ∃ (T : Type) (_ : Field T) (_ : Algebra K T) (_ : FiniteDimensional K T),
      Nonempty (R →ₐ[K] T) := by
  obtain ⟨𝔪, _⟩ := Ideal.exists_maximal R
  let _ := Ideal.Quotient.field 𝔪
  exact ⟨R ⧸ 𝔪, inferInstance, inferInstance, finite_of_finite_type_of_isJacobsonRing K (R ⧸ 𝔪),
    ⟨Ideal.Quotient.mkₐ K 𝔪⟩⟩

end Coefficients

variable {L : Type} [Field L] [NumberField L]
  {A B : Over (Spec (.of (𝓞 L)))} [IsAbelianScheme A] [ModuleObj O A]
  [IsAbelianScheme B] [ModuleObj O B]

/-- The two Néron extensions still compose to multiplication by `m`. -/
theorem HasLinearPair.of_generic {X Y : Over (Spec (.of L))}
    [AddObj X] [ModuleObj O X] [AddObj Y] [ModuleObj O Y]
    {p : (Over.map (genericBase L)).obj X ⟶ A} {q : (Over.map (genericBase L)).obj Y ⟶ B}
    (h : HasLinearPair O m X Y) (hp : IsGroupBaseChange (R := O) _ p)
    (hq : IsGroupBaseChange (R := O) _ q) : HasLinearPair O m A B := by
  obtain ⟨f, g, _, _, fg, gf⟩ := h
  obtain ⟨a, ⟨la, ea⟩, _⟩ := existsUnique_abelian_linearHom_numberField hp hq f
  obtain ⟨d, ⟨ld, ed⟩, _⟩ := existsUnique_abelian_linearHom_numberField hq hp g
  have : IsSchemeTheoreticallyDominant (genericBase L) :=
    isSchemeTheoreticallyDominant_specMap _ (IsFractionRing.injective (𝓞 L) L)
  exact ⟨a, d, la, ld, composite_multiple hp ea ed fg, composite_multiple hq ed ea gf⟩

variable {η₁ η₂ : L →+* ℂ}
  {X Y : Over (Spec (.of ℂ))} [AddObj X] [ModuleObj O X] [AddObj Y] [ModuleObj O Y]
  {p : (Over.map (specMap (η₁.comp (algebraMap (𝓞 L) L)))).obj X ⟶ A}
  {q : (Over.map (specMap (η₂.comp (algebraMap (𝓞 L) L)))).obj Y ⟶ B}
  (hp : IsGroupBaseChange (R := O) _ p) (hq : IsGroupBaseChange (R := O) _ q)
  (f : X ⟶ Y) (g : Y ⟶ X) [IsLinear (R := O) f] [IsLinear (R := O) g]
  (fg : f ≫ g = m • 𝟙 X) (gf : g ≫ f = m • 𝟙 Y)

include hp hq fg gf

/-- Specialize on the fixed models over a number field containing both images of `L`.
The integer is unchanged; the specialized maps need not be the original complex maps. -/
theorem exists_numberField_linear_pair :
    ∃ (T : Type) (_ : Field T) (_ : NumberField T) (τ : T →+* ℂ) (j₁ j₂ : L →+* T),
      τ.comp j₁ = η₁ ∧ τ.comp j₂ = η₂ ∧ HasLinearPair O m
        ((Over.pullback (specMap (j₁.comp (algebraMap (𝓞 L) L)))).obj A)
        ((Over.pullback (specMap (j₂.comp (algebraMap (𝓞 L) L)))).obj B) := by
  let K := IntermediateField.normalClosure ℚ L ℂ
  let _ : NumberField K := ⟨⟩
  let k (η : L →+* ℂ) := η.codRestrict K fun x ↦ η.toRatAlgHom.fieldRange_le_normalClosure ⟨x, rfl⟩
  let a (η : L →+* ℂ) := (k η).comp (algebraMap (𝓞 L) L)
  obtain ⟨R, _, hR⟩ := pair_coefficients (a := a η₁) (b := a η₂) hp hq ⟨f, g, ‹_›, ‹_›, fg, gf⟩
  obtain ⟨T, _, _, _, ⟨σ⟩⟩ := finite_specialization R
  let _ := NumberField.of_module_finite K T
  let τ : T →ₐ[K] ℂ := IsAlgClosed.lift
  let j (η : L →+* ℂ) := (algebraMap K T).comp (k η)
  have ext (η : L →+* ℂ) : τ.toRingHom.comp (j η) = η := RingHom.ext fun x ↦ τ.commutes (k η x)
  have compat (η : L →+* ℂ) : σ.toRingHom.comp ((algebraMap K R).comp (a η)) =
      (j η).comp (algebraMap (𝓞 L) L) := RingHom.ext fun x ↦ σ.commutes (a η x)
  obtain ⟨_, hu, _⟩ := factor_linear_base_change _ _ (spMap_comp_eq (compat η₁))
    (Variety.isGroupBaseChange_counit (O := O) (A := A) _)
  obtain ⟨_, hv, _⟩ := factor_linear_base_change _ _ (spMap_comp_eq (compat η₂))
    (Variety.isGroupBaseChange_counit (O := O) (A := B) _)
  exact ⟨T, inferInstance, inferInstance, τ.toRingHom, j η₁, j η₂, ext η₁, ext η₂, hR.baseChange hu hv⟩

/-- Extend the specialized pair to the two prescribed integral base changes over `𝓞 T`. -/
theorem exists_integral_linear_pair :
    ∃ (T : Type) (_ : Field T) (_ : NumberField T) (τ : T →+* ℂ) (j₁ j₂ : L →+* T),
      τ.comp j₁ = η₁ ∧ τ.comp j₂ = η₂ ∧ HasLinearPair O m
        ((Over.pullback (specMap (RingOfIntegers.mapRingHom j₁))).obj A)
        ((Over.pullback (specMap (RingOfIntegers.mapRingHom j₂))).obj B) := by
  obtain ⟨T, _, _, τ, j₁, j₂, e₁, e₂, h⟩ := exists_numberField_linear_pair hp hq f g fg gf
  obtain ⟨_, hu, _⟩ := factor_linear_base_change (genericBase T)
    (specMap (RingOfIntegers.mapRingHom j₁)) (spMap_comp_eq rfl)
    (Variety.isGroupBaseChange_counit (O := O) (A := A) (specMap (j₁.comp (algebraMap (𝓞 L) L))))
  obtain ⟨_, hv, _⟩ := factor_linear_base_change (genericBase T)
    (specMap (RingOfIntegers.mapRingHom j₂)) (spMap_comp_eq rfl)
    (Variety.isGroupBaseChange_counit (O := O) (A := B) (specMap (j₂.comp (algebraMap (𝓞 L) L))))
  exact ⟨T, inferInstance, inferInstance, τ, j₁, j₂, e₁, e₂, h.of_generic hu hv⟩

#print axioms HasLinearPair.baseChange
#print axioms HasLinearPair.of_generic
#print axioms exists_numberField_linear_pair
#print axioms exists_integral_linear_pair
end TorsionFields.Geometry.CMModel
