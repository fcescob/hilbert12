import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Locus
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.NoetherNormalization

/-! Finite étale charts on dense affine opens in characteristic zero. -/
noncomputable section
namespace TorsionFields.Geometry.VerticalBranch
open AlgebraicGeometry CategoryTheory
open scoped nonZeroDivisors

section Algebra

variable (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
  [Module.Finite R S] [FaithfulSMul R S]

/-- The extension of fraction fields is separable, so the generic point of the
source belongs to the étale locus. -/
theorem isEtaleAt_bot_of_charZero [IsDomain R] [IsDomain S] [CharZero R] :
    Algebra.IsEtaleAt R (⊥ : Ideal S) := by
  let L := Localization.AtPrime (⊥ : Ideal S)
  have : IsFractionRing S L := by
    simpa [Ideal.primeCompl_bot] using Localization.isLocalization (M := (⊥ : Ideal S).primeCompl)
  let : Field L := IsFractionRing.toField S
  have : FaithfulSMul R L := by
    rw [faithfulSMul_iff_algebraMap_injective, IsScalarTower.algebraMap_eq R S L]
    exact (IsFractionRing.injective S L).comp (FaithfulSMul.algebraMap_injective R S)
  let := FractionRing.liftAlgebra R L
  have : Algebra.IsAlgebraic (FractionRing R) L := isAlgebraic_of_isFractionRing R S _ _
  have : Algebra.FormallyEtale (FractionRing R) L := .of_isSeparable _ _
  have : Algebra.FormallyEtale R (FractionRing R) := .of_isLocalization R⁰
  exact Algebra.FormallyEtale.comp R (FractionRing R) L

/-- Shrink by an element of the *base*. Integrality ensures that the principal
ideal cutting out the complement of a generic étale neighborhood contracts
nontrivially. -/
theorem exists_etale_away_base [IsDomain R] [IsDomain S] [CharZero R] [IsNoetherianRing R] :
    ∃ s : R, s ≠ 0 ∧ Algebra.Etale R (Localization.Away (algebraMap R S s)) := by
  have : Algebra.FinitePresentation R S := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have := isEtaleAt_bot_of_charZero R S
  obtain ⟨f, hf, he⟩ := Algebra.exists_etale_of_isEtaleAt (R := R) (⊥ : Ideal S)
  have hn : Ideal.span {f} ≠ (⊥ : Ideal S) := Ideal.span_singleton_eq_bot.not.mpr hf
  obtain ⟨s, hs, hs₀⟩ := (Submodule.ne_bot_iff _).mp (Ideal.under_ne_bot R hn)
  have hle : PrimeSpectrum.basicOpen (algebraMap R S s) ≤ PrimeSpectrum.basicOpen f :=
    (PrimeSpectrum.basicOpen_le_basicOpen_iff _ _).mpr (Ideal.le_radical hs)
  exact ⟨s, hs₀, Algebra.basicOpen_subset_etaleLocus_iff_etale.mp
    (fun _ hx ↦ Algebra.basicOpen_subset_etaleLocus_iff_etale.mpr he (hle hx))⟩

/-- The localized map, with an arbitrary realization `B` of the source open
(e.g. its ring of sections), is injective, finite and étale. -/
theorem finite_etale_away_map (s : R) (he : Algebra.Etale R (Localization.Away (algebraMap R S s)))
    (B : Type*) [CommRing B] [Algebra S B] [Algebra R B] [IsScalarTower R S B]
    [IsLocalization.Away (algebraMap R S s) B] :
    letI := (IsLocalization.Away.map (Localization.Away s) B (algebraMap R S) s).toAlgebra
    IsScalarTower R (Localization.Away s) B ∧ FaithfulSMul (Localization.Away s) B ∧
      Module.Finite (Localization.Away s) B ∧ Algebra.Etale (Localization.Away s) B := by
  let A := Localization.Away s
  let : Algebra A B := (IsLocalization.Away.map A B (algebraMap R S) s).toAlgebra
  have ht : IsScalarTower R A B := by
    apply IsScalarTower.of_algebraMap_eq'
    change algebraMap R B = (IsLocalization.Away.map A B (algebraMap R S) s).comp _
    rw [IsLocalization.Away.map, IsLocalization.map_comp, ← IsScalarTower.algebraMap_eq]
  have : Algebra.Etale R B := Algebra.Etale.of_equiv
    ((IsLocalization.algEquiv (.powers (algebraMap R S s))
      (Localization.Away (algebraMap R S s)) B).restrictScalars R)
  have : Algebra.Etale R A := .of_isLocalizationAway s
  refine ⟨ht, ?_, .of_isLocalization R S (.powers s), Algebra.Etale.of_restrictScalars R A B⟩
  apply (faithfulSMul_iff_algebraMap_injective _ _).mpr
  apply (IsLocalization.Away.map_injective_iff B (S := A) (algebraMap R S) s).mpr
  intro x hx
  rw [map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective R S)] at hx
  exact ⟨0, by rw [hx, mul_zero]⟩

end Algebra

variable {k : Type} [Field k] [CharZero k] {X : Scheme.{0}} [IsIntegral X]
  (π : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType π]

/-- The chart is a principal open of the given affine open. Its algebra over the
localized polynomial ring is compatible with the original structure map `π`. -/
theorem exists_basicOpen_finite_etale_chart {V : X.Opens} [Nonempty V] (hV : IsAffineOpen V) :
    ∃ f : Γ(X, V), f ≠ 0 ∧ Nonempty (X.basicOpen f) ∧ IsAffineOpen (X.basicOpen f) ∧
      letI := ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ π.appLE ⊤ (X.basicOpen f) le_top).hom.toAlgebra
      ∃ (d : ℕ) (s : MvPolynomial (Fin d) k), s ≠ 0 ∧
        ∃ _ : Algebra (Localization.Away s) Γ(X, X.basicOpen f),
          IsScalarTower k (Localization.Away s) Γ(X, X.basicOpen f) ∧
          FaithfulSMul (Localization.Away s) Γ(X, X.basicOpen f) ∧
          Module.Finite (Localization.Away s) Γ(X, X.basicOpen f) ∧
          Algebra.Etale (Localization.Away s) Γ(X, X.basicOpen f) := by
  let i := (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ π.appLE ⊤ V le_top
  let : Algebra k Γ(X, V) := i.hom.toAlgebra
  have : Algebra.FiniteType k Γ(X, V) :=
    (π.finiteType_appLE (isAffineOpen_top _) hV le_top).comp
      (.of_surjective _ (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso _).inv).2)
  obtain ⟨d, g, hg, hfin⟩ := exists_finite_inj_algHom_of_fg k Γ(X, V)
  let P := MvPolynomial (Fin d) k
  let : Algebra P Γ(X, V) := g.toRingHom.toAlgebra
  have : IsScalarTower k P Γ(X, V) := .of_algebraMap_eq fun x ↦ (g.commutes x).symm
  have : Module.Finite P Γ(X, V) := hfin
  have : FaithfulSMul P Γ(X, V) := (faithfulSMul_iff_algebraMap_injective _ _).mpr hg
  obtain ⟨s, hs, he⟩ := exists_etale_away_base P Γ(X, V)
  let f := algebraMap P Γ(X, V) s
  have hf : f ≠ 0 := (map_ne_zero_iff _ hg).mpr hs
  refine ⟨f, hf, ?_, hV.basicOpen f, d, s, hs, ?_⟩
  · simpa using (TopologicalSpace.Opens.not_nonempty_iff_eq_bot _).not.mpr
      ((basicOpen_eq_bot_iff f).not.mpr hf)
  let B := Γ(X, X.basicOpen f)
  let : Algebra k B :=
    ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ π.appLE ⊤ (X.basicOpen f) le_top).hom.toAlgebra
  have : IsScalarTower k Γ(X, V) B := by
    apply IsScalarTower.of_algebraMap_eq'
    change _ = (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom.comp i.hom
    unfold i
    erw [← CommRingCat.hom_comp, Category.assoc, π.appLE_map]
    rfl
  let : Algebra P B := Algebra.compHom B (algebraMap P Γ(X, V))
  have : IsScalarTower P Γ(X, V) B := .of_algebraMap_eq' rfl
  have : IsScalarTower k P B := .to₁₂₄ k P Γ(X, V) B
  have : IsLocalization.Away f B := hV.isLocalization_basicOpen f
  let a := (IsLocalization.Away.map (Localization.Away s) B (algebraMap P Γ(X, V)) s).toAlgebra
  obtain ⟨ht, hi, hfin', he'⟩ := finite_etale_away_map P Γ(X, V) s he B
  exact ⟨a, IsScalarTower.to₁₃₄ k P (Localization.Away s) B, hi, hfin', he'⟩

/-- Every nonempty open of an integral variety in characteristic zero contains
an affine open finite étale and dominant over a principal open of affine space. -/
theorem exists_affine_finite_etale_chart (W : X.Opens) [Nonempty W] :
    ∃ U : X.Opens, U ≤ W ∧ Nonempty U ∧ IsAffineOpen U ∧
      letI := ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ π.appLE ⊤ U le_top).hom.toAlgebra
      ∃ (d : ℕ) (s : MvPolynomial (Fin d) k), s ≠ 0 ∧
        ∃ _ : Algebra (Localization.Away s) Γ(X, U),
          IsScalarTower k (Localization.Away s) Γ(X, U) ∧ FaithfulSMul (Localization.Away s) Γ(X, U) ∧
          Module.Finite (Localization.Away s) Γ(X, U) ∧ Algebra.Etale (Localization.Away s) Γ(X, U) := by
  obtain ⟨x, hx⟩ := Classical.choice ‹Nonempty W›
  obtain ⟨V, hV, hxV, hVW⟩ := exists_isAffineOpen_mem_and_subset hx
  have : Nonempty V := ⟨x, hxV⟩
  obtain ⟨f, -, hn, ha, hc⟩ := exists_basicOpen_finite_etale_chart π hV
  exact ⟨X.basicOpen f, (X.basicOpen_le f).trans hVW, hn, ha, hc⟩

#print axioms exists_basicOpen_finite_etale_chart
#print axioms exists_affine_finite_etale_chart
end TorsionFields.Geometry.VerticalBranch
