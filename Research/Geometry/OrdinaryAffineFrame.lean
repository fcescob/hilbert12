import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.Polynomial

/-! Simultaneous étale coordinates and differential bases on affine neighborhoods. -/
namespace TorsionFields.Geometry.OrdinaryAffineFrame
open AlgebraicGeometry CategoryTheory KaehlerDifferential

universe u
variable {O : Type u} [CommRing O] {X : Scheme.{u}} {V W U : X.Opens}

/-- The coefficient homomorphism in the affine presentation of an open. -/
noncomputable abbrev coeff (π : X ⟶ Spec (.of O)) (hW : IsAffineOpen W) : O →+* Γ(X, W) :=
  (Spec.preimage (hW.fromSpec ≫ π)).hom

theorem coeff_restrict (π : X ⟶ Spec (.of O)) (hV : IsAffineOpen V) (hW : IsAffineOpen W)
    (e : W ≤ V) : coeff π hW = (X.presheaf.map (homOfLE e).op).hom.comp (coeff π hV) := by
  unfold coeff
  rw [← hV.map_fromSpec hW (homOfLE e).op, Category.assoc, Spec.preimage_comp,
    Spec.preimage_map, CommRingCat.hom_comp]

private theorem coeff_eq_appLE (π : X ⟶ Spec (.of O)) (hV : IsAffineOpen V)
    (e : V ≤ π ⁻¹ᵁ ⊤) :
    coeff π hV = (π.appLE ⊤ V e).hom.comp (Scheme.ΓSpecIso (.of O)).inv.hom := by
  unfold coeff
  rw [← IsAffineOpen.SpecMap_appLE_fromSpec π (isAffineOpen_top _) hV e,
    IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp, Spec.preimage_map,
    CommRingCat.hom_comp]

private theorem standardSmooth_away {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) [Algebra B C] (r : B) [IsLocalization.Away r C]
    (h : letI := f.toAlgebra; Algebra.IsStandardSmooth A (Localization.Away r)) :
    ((algebraMap B C).comp f).IsStandardSmooth := by
  let := f.toAlgebra
  let := ((algebraMap B C).comp f).toAlgebra
  have : IsScalarTower A B C := .of_algebraMap_eq' rfl
  have : Algebra.IsStandardSmooth A (Localization.Away r) := h
  exact Algebra.IsStandardSmooth.of_algEquiv
    ((IsLocalization.algEquiv (.powers r) (Localization.Away r) C).restrictScalars A)

/-- Shrink inside the prescribed neighborhood before applying the standard
smoothness criterion at the chosen prime. -/
private theorem exists_standardSmooth {π : X ⟶ Spec (.of O)} [LocallyOfFinitePresentation π]
    {y : X} (hs : (π.stalkMap y).hom.FormallySmooth) (hy : y ∈ U) :
    ∃ (V : X.Opens) (hV : IsAffineOpen V), y ∈ V ∧ V ≤ U ∧ (coeff π hV).IsStandardSmooth := by
  obtain ⟨_, ⟨V, hV, rfl⟩, hyV, hVU⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hy U.2
  have e : V ≤ π ⁻¹ᵁ ⊤ := by rw [π.preimage_top]; exact le_top
  let := (π.appLE ⊤ V e).hom.toAlgebra
  have : Algebra.FinitePresentation Γ(Spec (.of O), ⊤) Γ(X, V) :=
    π.finitePresentation_appLE (isAffineOpen_top _) hV e
  let q := hV.primeIdealOf ⟨y, hyV⟩
  have : Algebra.IsSmoothAt Γ(Spec (.of O), ⊤) q.asIdeal :=
    (formallySmooth_stalkMap_iff ⊤ (isAffineOpen_top _) V hV e hyV).mp hs
  obtain ⟨r, hr, hstd⟩ := Algebra.IsSmoothAt.exists_notMem_isStandardSmooth
    Γ(Spec (.of O), ⊤) q.asIdeal
  have hyr : y ∈ X.basicOpen r := by
    have h : q ∈ hV.fromSpec ⁻¹ᵁ X.basicOpen r := by
      rw [hV.fromSpec_preimage_basicOpen]
      exact hr
    have h' : hV.fromSpec q ∈ X.basicOpen r := h
    exact (show hV.fromSpec q = y from hV.fromSpec_primeIdealOf ⟨y, hyV⟩) ▸ h'
  refine ⟨X.basicOpen r, hV.basicOpen r, hyr, (X.basicOpen_le r).trans hVU, ?_⟩
  rw [coeff_eq_appLE π _ ((X.basicOpen_le r).trans e),
    RingHom.isStandardSmooth_respectsIso.cancel_left_isIso,
    ← π.appLE_map e (homOfLE (X.basicOpen_le r)).op]
  have : IsLocalization.Away r Γ(X, X.basicOpen r) := hV.isLocalization_basicOpen r
  exact standardSmooth_away (C := Γ(X, X.basicOpen r)) (π.appLE ⊤ V e).hom r hstd

private theorem formallyEtale_of_etale {A B : Type u} [CommRing A] [CommRing B]
    {f : A →+* B} (h : f.Etale) : f.FormallyEtale := by
  let := f.toAlgebra
  have : Algebra.Etale A B := h
  exact inferInstanceAs (Algebra.FormallyEtale A B)

private theorem etale_restrict (hV : IsAffineOpen V) (hW : IsAffineOpen W) (e : W ≤ V) :
    (X.presheaf.map (homOfLE e).op).hom.Etale := by
  have h := Scheme.Hom.etale_appLE (𝟙 X) hV hW e
  simp only [Scheme.Hom.appLE, Scheme.Hom.id_app] at h
  change (𝟙 Γ(X, V) ≫ X.presheaf.map (homOfLE e).op).hom.Etale at h
  rwa [Category.id_comp] at h

/-- Take the polynomial differential basis across the formally étale map. -/
theorem basis_of_formallyEtale {A : Type u} [CommRing A] [Algebra O A] {n : ℕ}
    (s : Fin n → A) (he : (MvPolynomial.aeval (R := O) s).toRingHom.FormallyEtale) :
    ∃ b : Module.Basis (Fin n) A Ω[A⁄O], ∀ i, b i = D O A (s i) := by
  let P := MvPolynomial (Fin n) O
  let f := MvPolynomial.aeval (R := O) s
  let : Algebra P A := f.toRingHom.toAlgebra
  have : IsScalarTower O P A := .of_algebraMap_eq' f.comp_algebraMap.symm
  have : Algebra.FormallyEtale P A := he
  refine ⟨((mvPolynomialBasis O (Fin n)).baseChange A).map
    (tensorKaehlerEquivOfFormallyEtale O P A), fun i ↦ ?_⟩
  rw [Module.Basis.map_apply, Module.Basis.baseChange_apply, mvPolynomialBasis_apply,
    tensorKaehlerEquivOfFormallyEtale_apply, mapBaseChange_tmul, one_smul, map_D]
  exact congrArg (D O A) (MvPolynomial.aeval_X s i)

variable [IsNoetherianRing O]

/-- Every affine open carrying such a frame is smooth over the coefficient ring. -/
theorem smooth_of_frame (π : X ⟶ Spec (.of O)) [LocallyOfFiniteType π]
    (hW : IsAffineOpen W) {n : ℕ} (s : Fin n → Γ(X, W))
    (he : letI := (coeff π hW).toAlgebra; (MvPolynomial.aeval (R := O) s).toRingHom.FormallyEtale) :
    letI := (coeff π hW).toAlgebra; Algebra.Smooth O Γ(X, W) := by
  let := (coeff π hW).toAlgebra
  let P := MvPolynomial (Fin n) O
  let f := MvPolynomial.aeval (R := O) s
  let : Algebra P Γ(X, W) := f.toRingHom.toAlgebra
  have : IsScalarTower O P Γ(X, W) := .of_algebraMap_eq' f.comp_algebraMap.symm
  have : Algebra.FormallyEtale P Γ(X, W) := he
  refine ⟨Algebra.FormallySmooth.comp O P Γ(X, W), ?_⟩
  change (coeff π hW).FinitePresentation
  unfold coeff
  rw [← HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation), Spec.map_preimage]
  infer_instance

/-- A single finite tuple gives étale polynomial coordinates and an exact
basis of Kähler differentials after restriction to *every* affine subopen. -/
theorem exists_frame {π : X ⟶ Spec (.of O)} [LocallyOfFiniteType π] {y : X}
    (hs : (π.stalkMap y).hom.FormallySmooth) (hy : y ∈ U) :
    ∃ (V : X.Opens) (_ : IsAffineOpen V) (_ : y ∈ V) (_ : V ≤ U)
      (n : ℕ) (t : Fin n → Γ(X, V)), ∀ (W : X.Opens) (hW : IsAffineOpen W) (e : W ≤ V),
      letI := (coeff π hW).toAlgebra
      let s := fun i ↦ (X.presheaf.map (homOfLE e).op).hom (t i)
      (∃ b : Module.Basis (Fin n) Γ(X, W) Ω[Γ(X, W)⁄O], ∀ i, b i = D O _ (s i)) ∧
        (MvPolynomial.aeval (R := O) s).toRingHom.FormallyEtale := by
  obtain ⟨V, hV, hyV, hVU, hstd⟩ := exists_standardSmooth hs hy
  obtain ⟨n, g, hg, het⟩ := hstd.exists_etale_mvPolynomial
  refine ⟨V, hV, hyV, hVU, n, fun i ↦ g (MvPolynomial.X i), fun W hW e ↦ ?_⟩
  let := (coeff π hW).toAlgebra
  let r := (X.presheaf.map (homOfLE e).op).hom
  let s := fun i ↦ r (g (MvPolynomial.X i))
  have eq : (MvPolynomial.aeval (R := O) s).toRingHom = r.comp g := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change MvPolynomial.aeval s (MvPolynomial.C a) = r (g (MvPolynomial.C a))
      rw [MvPolynomial.aeval_C]
      exact DFunLike.congr_fun ((coeff_restrict π hV hW e).trans
        (congrArg (RingHom.comp r) hg.symm)) a
    · intro i
      exact MvPolynomial.aeval_X s i
  have he : (MvPolynomial.aeval (R := O) s).toRingHom.FormallyEtale := by
    rw [eq]
    exact (formallyEtale_of_etale het).comp (formallyEtale_of_etale (etale_restrict hV hW e))
  exact ⟨basis_of_formallyEtale s he, he⟩

#print axioms coeff
#print axioms coeff_restrict
#print axioms basis_of_formallyEtale
#print axioms smooth_of_frame
#print axioms exists_frame
end TorsionFields.Geometry.OrdinaryAffineFrame
