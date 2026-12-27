import Research.Geometry.VerticalBranch
import Mathlib.AlgebraicGeometry.Normalization
import Mathlib.AlgebraicGeometry.SpreadingOut
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.NoetherNormalization

/-! Normalization in the function field of an integral scheme. Finiteness for
varieties in characteristic zero follows from Noether normalization and the
trace pairing over a polynomial ring. -/
noncomputable section
namespace TorsionFields.Geometry.VerticalBranch
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing CoprimeLifting
open scoped nonZeroDivisors

/-- Finiteness in the fraction field, without a separability hypothesis on
any choice of parameters. -/
theorem finite_integralClosure_of_finiteType (k R K : Type) [Field k] [CharZero k]
    [CommRing R] [IsDomain R] [Algebra k R] [Algebra.FiniteType k R]
    [Field K] [Algebra R K] [IsFractionRing R K] : Module.Finite R (integralClosure R K) := by
  obtain ⟨n, f, hf, hfin⟩ := exists_finite_inj_algHom_of_fg k R
  let P := MvPolynomial (Fin n) k
  let F := FractionRing P
  let C := integralClosure R K
  let : Algebra P R := f.toRingHom.toAlgebra
  have : Module.Finite P R := hfin
  let : Algebra P K := Algebra.compHom K (algebraMap P R)
  have : IsScalarTower P R K := .of_algebraMap_eq' rfl
  have hi : Function.Injective (algebraMap P K) := (IsFractionRing.injective R K).comp hf
  let : Algebra F K := (IsFractionRing.lift hi : F →+* K).toAlgebra
  have : IsScalarTower P F K := .of_algebraMap_eq fun a => (IsFractionRing.lift_algebraMap hi a).symm
  have : FaithfulSMul P K := FaithfulSMul.trans P F K
  have : FaithfulSMul P R := FaithfulSMul.tower_bot P R K
  have : Module.Finite F K := Module.Finite.of_isLocalization P R P⁰
  let : Algebra P C := Algebra.compHom C (algebraMap P R)
  have : IsScalarTower P R C := .of_algebraMap_eq' rfl
  have : IsScalarTower P C K := .of_algebraMap_eq' rfl
  have : IsIntegrallyClosedIn C K := IsIntegrallyClosedIn.of_isIntegralClosure R
  have : Algebra.IsIntegral P C := Algebra.IsIntegral.trans (A := R)
  have : IsIntegralClosure C P K := .of_isIntegrallyClosedIn
  have : Module.Finite P C := IsIntegralClosure.finite P F K C
  exact Module.Finite.of_restrictScalars_finite P R C

variable (X : Scheme.{0}) [IsIntegral X]

/-- The generic point with its function field. -/
abbrev varietyGeneric : Spec X.functionField ⟶ X := X.fromSpecStalk (genericPoint X)

/-- The normalization of an integral scheme in its own function field. -/
abbrev normalVariety : Scheme.{0} := (varietyGeneric X).normalization

/-- The normalization morphism. -/
abbrev normalMap : normalVariety X ⟶ X := (varietyGeneric X).fromNormalization

/-- The generic point of the normalization, with the original function field. -/
abbrev normalGeneric : Spec X.functionField ⟶ normalVariety X := (varietyGeneric X).toNormalization

instance varietyGeneric_dominant : IsDominant (varietyGeneric X) := by
  refine ⟨(dense_iff_closure_eq.mpr (genericPoint_spec X).def).mono ?_⟩
  exact Set.singleton_subset_iff.mpr ⟨_, Scheme.fromSpecStalk_closedPoint⟩

@[reassoc (attr := simp)]
lemma normalGeneric_normalMap : normalGeneric X ≫ normalMap X = varietyGeneric X :=
  Scheme.Hom.toNormalization_fromNormalization _

instance normalMap_surjective : Surjective (normalMap X) := by
  have : IsDominant (normalGeneric X ≫ normalMap X) := by
    rw [normalGeneric_normalMap]; infer_instance
  have := IsDominant.of_comp (normalGeneric X) (normalMap X)
  exact surjective_of_isDominant_of_isClosed_range _ (normalMap X).isClosedMap.isClosed_range

/-- For nonempty opens, the ring in which relative normalization takes the
integral closure is the function field, with its usual algebra structure. -/
private def closureEquiv (U : X.Opens) [Nonempty U] :
    letI := ((varietyGeneric X).app U).hom.toAlgebra
    integralClosure Γ(X, U) X.functionField ≃ₐ[Γ(X, U)]
      integralClosure Γ(X, U) Γ(Spec X.functionField, (varietyGeneric X) ⁻¹ᵁ U) := by
  letI := ((varietyGeneric X).app U).hom.toAlgebra
  have hx : genericPoint X ∈ U := ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr
    (by simpa using ‹Nonempty U›)
  have he : (varietyGeneric X) ⁻¹ᵁ U = ⊤ := by
    refine top_unique fun p _ ↦ ?_
    have : Subsingleton (Spec X.functionField) := inferInstanceAs
      (Subsingleton (Spec (CommRingCat.of X.functionField)))
    rw [Subsingleton.elim p (closedPoint X.functionField)]
    change (X.fromSpecStalk _) _ ∈ U
    rwa [Scheme.fromSpecStalk_closedPoint]
  let e := (Scheme.ΓSpecIso X.functionField).symm ≪≫
    (Spec X.functionField).presheaf.mapIso (eqToIso he).op
  let a : X.functionField ≃ₐ[Γ(X, U)] Γ(Spec X.functionField, (varietyGeneric X) ⁻¹ᵁ U) :=
    AlgEquiv.ofRingEquiv (f := e.commRingCatIsoToRingEquiv) fun x ↦
      ConcreteCategory.congr_hom (Scheme.fromSpecStalk_app hx).symm x
  exact (a.subalgebraMap _).trans (Subalgebra.equivOfEq _ _ (integralClosure_map_algEquiv a))

/-- Sections on the inverse image of a nonempty affine open. -/
def normalMap_sections {U : X.Opens} [Nonempty U] (hU : IsAffineOpen U) :
    integralClosure Γ(X, U) X.functionField ≃+* Γ(normalVariety X, normalMap X ⁻¹ᵁ U) :=
  (closureEquiv X U).toRingEquiv.trans
    ((varietyGeneric X).normalizationObjIso hU).symm.commRingCatIsoToRingEquiv

lemma normalMap_app {U : X.Opens} [Nonempty U] (hU : IsAffineOpen U) :
    ((normalMap X).app U).hom = (normalMap_sections X hU).toRingHom.comp
      (algebraMap Γ(X, U) (integralClosure Γ(X, U) X.functionField)) := by
  rw [Scheme.Hom.fromNormalization_app _ hU]
  ext x
  exact congrArg ((varietyGeneric X).normalizationObjIso hU).inv ((closureEquiv X U).commutes x).symm

/-- Every stalk of the normalization is integrally closed. -/
theorem normalVariety_integrallyClosed (x : normalVariety X) :
    IsIntegrallyClosed ((normalVariety X).presheaf.stalk x) := by
  obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset
    (show normalMap X x ∈ (⊤ : X.Opens) from trivial)
  have : Nonempty U := ⟨_, hx⟩
  let V := normalMap X ⁻¹ᵁ U
  let y : V := ⟨x, hx⟩
  have : Nonempty V := ⟨y⟩
  have := functionField_isFractionRing_of_isAffineOpen X U hU
  have : IsIntegrallyClosed (integralClosure Γ(X, U) X.functionField) :=
    integralClosure.isIntegrallyClosedOfFiniteExtension X.functionField
  have : IsIntegrallyClosed Γ(normalVariety X, V) :=
    IsIntegrallyClosed.of_equiv (normalMap_sections X hU)
  let := (normalVariety X).presheaf.algebra_section_stalk y
  have hV := hU.preimage (normalMap X)
  have := hV.isLocalization_stalk y
  exact isIntegrallyClosed_of_isLocalization _ _
    (hV.primeIdealOf y).asIdeal.primeCompl_le_nonZeroDivisors

omit [IsIntegral X] in
private lemma app_empty_surjective {Z : Scheme.{0}} (f : Z ⟶ X) (U : X.Opens)
    (h : ¬Nonempty U) : Function.Surjective (f.app U) := by
  have : U = ⊥ := Opens.ext (Set.not_nonempty_iff_eq_empty.mp (by simpa using h))
  subst U
  have : Subsingleton Γ(Z, f ⁻¹ᵁ ⊥) := by rw [Scheme.Hom.preimage_bot]; infer_instance
  exact Function.surjective_to_subsingleton _

/-- Normalization does not change an integral scheme with normal stalks. -/
theorem normalMap_isIso (hn : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) :
    IsIso (normalMap X) := by
  suffices IsClosedImmersion (normalMap X) from isIso_of_isClosedImmersion_of_surjective _
  refine isClosedImmersion_iff_isAffineHom.mpr ⟨inferInstance, fun U hU ↦ ?_⟩
  by_cases h : Nonempty U
  · have := normal_sections hn hU
    have := functionField_isFractionRing_of_isAffineOpen X U hU
    change Function.Surjective ((normalMap X).app U).hom
    rw [normalMap_app X hU]
    apply (normalMap_sections X hU).surjective.comp
    intro a
    obtain ⟨b, hb⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral a.property
    exact ⟨b, Subtype.ext hb⟩
  exact app_empty_surjective X _ U h

/-- The normalization is finite for a variety over a characteristic-zero field. -/
theorem normalMap_finite {k : Type} [Field k] [CharZero k]
    (π : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType π] : IsFinite (normalMap X) := by
  refine ⟨fun U hU ↦ ?_⟩
  by_cases h : Nonempty U
  · let i := ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ π.appLE ⊤ U le_top).hom
    let : Algebra k Γ(X, U) := i.toAlgebra
    have : Algebra.FiniteType k Γ(X, U) :=
      (π.finiteType_appLE (isAffineOpen_top _) hU le_top).comp
        (.of_surjective _ (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso _).inv).2)
    have := functionField_isFractionRing_of_isAffineOpen X U hU
    rw [normalMap_app X hU]
    exact (RingHom.Finite.of_surjective _ (normalMap_sections X hU).surjective).comp
      (RingHom.finite_algebraMap.mpr (finite_integralClosure_of_finiteType k _ _))
  exact RingHom.Finite.of_surjective _ (app_empty_surjective X _ U h)

/-- A dominant morphism acts on the generic point by its function field map. -/
@[reassoc]
lemma varietyGeneric_naturality {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) [IsDominant f] :
    Spec.map (functionFieldHom f) ≫ varietyGeneric Y = varietyGeneric X ≫ f := by
  rw [functionFieldHom, Spec.map_comp_assoc, varietyGeneric,
    Scheme.SpecMap_stalkSpecializes_fromSpecStalk, Scheme.SpecMap_stalkMap_fromSpecStalk]

/-- The normalization induces an isomorphism of function fields. -/
instance normalMap_functionFieldIso : IsIso (functionFieldHom (normalMap X)) := by
  have he : normalGeneric X (closedPoint X.functionField) = genericPoint (normalVariety X) := by
    have : Subsingleton (Spec X.functionField) := inferInstanceAs
      (Subsingleton (Spec (CommRingCat.of X.functionField)))
    exact (congrArg (normalGeneric X) (Subsingleton.elim _ _)).trans (map_generic (normalGeneric X))
  let r : (normalVariety X).functionField ⟶ X.functionField :=
    (normalVariety X).presheaf.stalkSpecializes (Specializes.of_eq he) ≫
      Scheme.stalkClosedPointTo (normalGeneric X)
  have hr' : Spec.map r ≫ varietyGeneric (normalVariety X) = normalGeneric X := by
    unfold r varietyGeneric
    rw [Spec.map_comp_assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
      Scheme.Spec_stalkClosedPointTo_fromSpecStalk]
  have hr : functionFieldHom (normalMap X) ≫ r = 𝟙 _ := by
    apply Spec.map_injective
    rw [← cancel_mono (varietyGeneric X), Spec.map_comp_assoc, varietyGeneric_naturality,
      ← Category.assoc, hr', normalGeneric_normalMap, Spec.map_id, Category.id_comp]
  refine ⟨r, hr, ?_⟩
  have : Mono r := ConcreteCategory.mono_of_injective r r.hom.injective
  rw [← cancel_mono r, Category.assoc, hr, Category.comp_id, Category.id_comp]

@[simp]
theorem normalMap_degree : degree (normalMap X) = 1 := by
  let f := functionFieldHom (normalMap X)
  apply Nat.eq_one_of_mul_eq_one_right (n := fieldDegree (inv f).hom)
  change fieldDegree f.hom * _ = _
  rw [← fieldDegree_comp, ← CommRingCat.hom_comp, IsIso.hom_inv_id]
  exact fieldDegree_id

/-- The inverse of the finite normalization over the generic point spreads
out to an isomorphism on a dense open of the original scheme. -/
theorem normalMap_iso_open [IsFinite (normalMap X)] :
    ∃ U : X.Opens, Dense (U : Set X) ∧ IsIso (normalMap X ∣_ U) := by
  obtain ⟨U, hx, s, hs, hs'⟩ := spread_out_of_isGermInjective' (𝟙 X) (normalMap X)
    (normalGeneric X) (by rw [normalGeneric_normalMap, Category.comp_id])
  refine ⟨U, U.isOpen.dense ⟨_, hx⟩, ?_⟩
  rw [Category.comp_id] at hs'
  let V := normalMap X ⁻¹ᵁ U
  have hi : Set.range s ⊆ Set.range V.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨u, rfl⟩
    change normalMap X (s u) ∈ U
    rw [← Scheme.Hom.comp_apply, hs']
    exact u.property
  let j := IsOpenImmersion.lift V.ι s hi
  have hj : j ≫ V.ι = s := IsOpenImmersion.lift_fac ..
  have e : j ≫ (normalMap X ∣_ U) = 𝟙 _ := by
    rw [← cancel_mono U.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, hj,
      hs', Category.id_comp]
  have : IsDominant (U.fromSpecStalkOfMem _ hx ≫ s) := by rw [← hs]; infer_instance
  have : IsDominant s := IsDominant.of_comp (U.fromSpecStalkOfMem _ hx) _
  have : IsDominant (j ≫ V.ι) := by rw [hj]; infer_instance
  have : IsDominant j := IsDominant.of_comp_of_isOpenImmersion _ V.ι
  have : IsClosedImmersion (j ≫ (normalMap X ∣_ U)) := by rw [e]; infer_instance
  have : IsClosedImmersion j := IsClosedImmersion.of_comp _ (normalMap X ∣_ U)
  have : Surjective j := surjective_of_isDominant_of_isClosed_range _ j.isClosedMap.isClosed_range
  have := isIso_of_isClosedImmersion_of_surjective j
  exact IsIso.of_isIso_fac_left e

end TorsionFields.Geometry.VerticalBranch

#print axioms TorsionFields.Geometry.VerticalBranch.normalVariety_integrallyClosed
#print axioms TorsionFields.Geometry.VerticalBranch.normalMap_isIso
#print axioms TorsionFields.Geometry.VerticalBranch.normalMap_finite
#print axioms TorsionFields.Geometry.VerticalBranch.normalMap_degree
#print axioms TorsionFields.Geometry.VerticalBranch.normalMap_iso_open
