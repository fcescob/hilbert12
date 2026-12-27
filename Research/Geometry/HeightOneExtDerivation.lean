import Research.Geometry.HeightOneExtIntersection
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Etale.Field

noncomputable section

namespace TorsionFields.Geometry.HeightOneExt

open KaehlerDifferential
open scoped TensorProduct

variable {k A B : Type*} [CommRing k] [CommRing A] [CommRing B]
  [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]

section Etale

variable [Algebra.FormallyEtale A B]

/-- A derivation with values in any module on the formally étale algebra is
uniquely determined by restriction to the base. -/
theorem derivation_ext (A : Type*) [CommRing A] [Algebra k A] [Algebra A B]
    [IsScalarTower k A B] [Algebra.FormallyEtale A B]
    {M : Type*} [AddCommGroup M] [Module k M] [Module B M] [Module A M]
    [IsScalarTower k A M] [IsScalarTower k B M] [IsScalarTower A B M]
    {D E : Derivation k B M} (h : ∀ a : A, D (algebraMap A B a) = E (algebraMap A B a)) :
    D = E := by
  have he : D.liftKaehlerDifferential = E.liftKaehlerDifferential := by
    apply (isBaseChange_of_formallyEtale k A B).algHom_ext'
    apply Derivation.liftKaehlerDifferential_unique
    apply Derivation.ext
    intro a
    change D.liftKaehlerDifferential (KaehlerDifferential.map k k A B (KaehlerDifferential.D k A a)) =
      E.liftKaehlerDifferential (KaehlerDifferential.map k k A B (KaehlerDifferential.D k A a))
    rw [map_D, Derivation.liftKaehlerDifferential_comp_D,
      Derivation.liftKaehlerDifferential_comp_D, h]
  exact D.liftKaehlerDifferential_comp.symm.trans (he ▸ E.liftKaehlerDifferential_comp)

/-- Extend across a formally étale map by base change of absolute differentials. -/
theorem existsUnique_of_formallyEtale (B : Type*) [CommRing B] [Algebra k B] [Algebra A B]
    [IsScalarTower k A B] [Algebra.FormallyEtale A B] (d : Derivation k A A) :
    ∃! D : Derivation k B B, ∀ a : A, D (algebraMap A B a) = algebraMap A B (d a) := by
  let f := (Algebra.linearMap A B).comp d.liftKaehlerDifferential
  let g := (isBaseChange_of_formallyEtale k A B).lift f
  let D := g.compDer (KaehlerDifferential.D k B)
  have he (a : A) : D (algebraMap A B a) = algebraMap A B (d a) := by
    change g (KaehlerDifferential.D k B (algebraMap A B a)) = _
    rw [← map_D k k A B, IsBaseChange.lift_eq, LinearMap.comp_apply,
      Derivation.liftKaehlerDifferential_comp_D, Algebra.linearMap_apply]
  exact ⟨D, he, fun E h ↦ derivation_ext A fun a ↦ (h a).trans (he a).symm⟩

/-- A second extension taking values in an overring agrees on the étale algebra. -/
private theorem agree {L : Type*} [CommRing L] [Algebra k L] [Algebra A L] [Algebra B L]
    [IsScalarTower k B L] [IsScalarTower k A L] [IsScalarTower A B L]
    (d : Derivation k A A) (D : Derivation k L L)
    (hD : ∀ a : A, D (algebraMap A L a) = algebraMap A L (d a))
    (E : Derivation k B B) (hE : ∀ a : A, E (algebraMap A B a) = algebraMap A B (d a))
    (b : B) : D (algebraMap B L b) = algebraMap B L (E b) := by
  have he : D.compAlgebraMap B = (Algebra.linearMap B L).compDer E := by
    apply derivation_ext A
    intro a
    change D (algebraMap B L (algebraMap A B a)) = algebraMap B L (E (algebraMap A B a))
    rw [hE, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, hD]
  exact DFunLike.congr_fun he b

end Etale

section Descent

variable {L : Type*} [Field L] [Algebra k L] [Algebra A L] [Algebra B L]
  [IsScalarTower k B L] [IsScalarTower k A L] [IsScalarTower A B L]
  [IsDomain A] [IsDomain B] [FaithfulSMul A B] [IsFractionRing B L]

omit [Algebra k B] [IsScalarTower k A B] [IsScalarTower k B L] [IsDomain A] [IsDomain B] in
/-- Étaleness after localization forces the field derivation to take each `b` to a
fraction with denominator outside the specified base prime. -/
private theorem local_denominator (p : Ideal A) [p.IsPrime]
    [Algebra.Etale (Localization.AtPrime p) (Localization.AtPrime p ⊗[A] B)]
    (d : Derivation k A A) (D : Derivation k L L)
    (hD : ∀ a : A, D (algebraMap A L a) = algebraMap A L (d a)) (b : B) :
    ∃ s ∉ p, ∃ c : B, algebraMap B L c =
      algebraMap B L (algebraMap A B s) * D (algebraMap B L b) := by
  let C := Localization.AtPrime p ⊗[A] B
  let : Algebra B C := Algebra.TensorProduct.rightAlgebra
  have : Algebra.FormallyEtale A C := Algebra.FormallyEtale.comp A (Localization.AtPrime p) C
  let S := Algebra.algebraMapSubmonoid B p.primeCompl
  have hu : ∀ y : S, IsUnit (algebraMap B L y.val) := by
    rintro ⟨_, a, ha, rfl⟩
    rw [isUnit_iff_ne_zero, Ne, IsFractionRing.to_map_eq_zero_iff,
      map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective A B)]
    exact fun h ↦ ha (h ▸ p.zero_mem)
  let : Algebra C L := (IsLocalization.lift (S := C) hu).toAlgebra
  have hcl (b : B) : algebraMap C L (algebraMap B C b) = algebraMap B L b :=
    IsLocalization.lift_eq hu b
  have : IsScalarTower B C L := .of_algebraMap_eq fun b ↦ (hcl b).symm
  have : IsScalarTower A C L := IsScalarTower.to₁₃₄ A B C L
  have : IsScalarTower k C L := IsScalarTower.to₁₃₄ k A C L
  obtain ⟨E, hE, -⟩ := existsUnique_of_formallyEtale C d
  have he := agree d D hD E hE (algebraMap B C b)
  rw [hcl] at he
  obtain ⟨⟨c, t, ht⟩, h⟩ := IsLocalization.surj S (E (algebraMap B C b))
  obtain ⟨s, hs, rfl⟩ := ht
  refine ⟨s, hs, c, ?_⟩
  change E (algebraMap B C b) * algebraMap B C (algebraMap A B s) = algebraMap B C c at h
  rw [he, mul_comm, ← hcl c, ← h, map_mul, hcl]

variable [IsNoetherianRing A] [IsIntegrallyClosed A] [IsIntegrallyClosed B] [Module.Finite A B]

omit [IsScalarTower k A B] in
/-- Restrict the field derivation to the finite normal algebra, using only the
étaleness of its localizations at height one. -/
private theorem descend (d : Derivation k A A) (D : Derivation k L L)
    (hD : ∀ a : A, D (algebraMap A L a) = algebraMap A L (d a))
    (het : ∀ (p : Ideal A) [p.IsPrime], p.height = 1 →
      Algebra.Etale (Localization.AtPrime p) (Localization.AtPrime p ⊗[A] B)) :
    ∃ E : Derivation k B B, ∀ a : A, E (algebraMap A B a) = algebraMap A B (d a) := by
  have h (b : B) : ∃ c : B, algebraMap B L c = D (algebraMap B L b) := by
    apply mem_of_base_height_one (A := A)
    intro p hp hheight
    have := het p hheight
    exact local_denominator p d D hD b
  choose f hf using h
  have inj := IsFractionRing.injective B L
  let E : Derivation k B B := Derivation.mk' {
    toFun := f
    map_add' := by
      intro b c
      apply inj
      rw [hf, map_add, D.map_add, map_add, hf, hf]
    map_smul' := by
      intro r b
      change f (r • b) = r • f b
      apply inj
      have hsmul (x : B) : algebraMap B L (r • x) = r • algebraMap B L x :=
        map_smul (IsScalarTower.toAlgHom k B L) r x
      rw [hf, hsmul, Derivation.map_smul, hsmul, hf] } (by
        intro b c
        change f (b * c) = b * f c + c * f b
        apply inj
        rw [hf, map_mul, Derivation.leibniz, map_add, map_mul, map_mul, hf, hf,
          smul_eq_mul, smul_eq_mul])
  refine ⟨E, fun a ↦ inj ?_⟩
  change algebraMap B L (f (algebraMap A B a)) = _
  rw [hf, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, hD]

end Descent

section Main

variable [IsDomain A] [IsDomain B] [FaithfulSMul A B] [IsNoetherianRing A]
  [IsIntegrallyClosed A] [IsIntegrallyClosed B] [Module.Finite A B]

attribute [local instance] FractionRing.liftAlgebra

/-- Every derivation of the base has a unique extension to a finite normal domain
which is generically separable and étale over each height-one localization. -/
theorem existsUnique_of_height_one_etale
    [Algebra.IsSeparable (FractionRing A) (FractionRing B)]
    (het : ∀ (p : Ideal A) [p.IsPrime], p.height = 1 →
      Algebra.Etale (Localization.AtPrime p) (Localization.AtPrime p ⊗[A] B))
    (d : Derivation k A A) :
    ∃! D : Derivation k B B, ∀ a : A, D (algebraMap A B a) = algebraMap A B (d a) := by
  let L := FractionRing B
  have : Algebra.FormallyEtale (FractionRing A) L := Algebra.FormallyEtale.of_isSeparable _ _
  have : Algebra.FormallyEtale A L := Algebra.FormallyEtale.comp A (FractionRing A) L
  obtain ⟨D, hD, huniq⟩ := existsUnique_of_formallyEtale L d
  obtain ⟨E, hE⟩ := descend d D hD het
  have he (F : Derivation k B B) (hF : ∀ a : A, F (algebraMap A B a) = algebraMap A B (d a))
      (b : B) : D (algebraMap B L b) = algebraMap B L (F b) := by
    obtain ⟨G, hG, -⟩ := existsUnique_of_formallyEtale L F
    have hGD : G = D := by
      apply huniq
      intro a
      rw [IsScalarTower.algebraMap_apply A B L, hG, hF, ← IsScalarTower.algebraMap_apply]
    exact hGD ▸ hG b
  exact ⟨E, hE, fun F hF ↦ Derivation.ext fun b ↦ IsFractionRing.injective B L
    ((he F hF b).symm.trans (he E hE b))⟩

end Main

#print axioms existsUnique_of_formallyEtale
#print axioms existsUnique_of_height_one_etale

end TorsionFields.Geometry.HeightOneExt
