import Research.Geometry.WildFrobeniusChart
import Mathlib.RingTheory.Valuation.ValuationSubring

/-! Passage from a generic Galois action to integral coordinate congruences.
The automorphism need not preserve the valuation ring. -/
noncomputable section
namespace TorsionFields.Geometry.CMModel.Wild
open AlgebraicGeometry CategoryTheory IsLocalRing ReturnComparison

variable {T A : Type} [Field T] [CommRing A] {V : ValuationSubring T} {X : Scheme.{0}}

private lemma fixes_eval (u : Spec (CommRingCat.of A) ⟶ X) [Mono u]
    (a : A →+* V) (x : A) (γ : T →+* T)
    (hγ : sp γ ≫ sp V.subtype ≫ sp a ≫ u = sp V.subtype ≫ sp a ≫ u) :
    γ (a x) = a x := by
  have he : γ.comp (V.subtype.comp a) = V.subtype.comp a := by
    apply sp_inj
    apply (cancel_mono u).mp
    simp only [sp_comp, Category.assoc]
    exact hγ
  exact RingHom.congr_fun he x

/-- Suppose the generic point of `P` transforms under `δ` by `ψ`, and
`δ` acts integrally and by `n`th powers modulo `I` on elements fixed by
the stabilizer of that generic point. Then the two sections lie in one
affine open and satisfy the same congruence on its coordinates. -/
theorem evaluates_of_generic_action [X.IsSeparated]
    (P : Spec (CommRingCat.of V) ⟶ X) (ψ : X ⟶ X) (n : ℕ) (I : Ideal V) (δ : T →+* T)
    (hact : sp δ ≫ sp V.subtype ≫ P = (sp V.subtype ≫ P) ≫ ψ)
    (hval : ∀ x : V, (∀ γ : T →+* T, sp γ ≫ sp V.subtype ≫ P = sp V.subtype ≫ P →
        γ x = x) → ∃ y : V, (y : T) = δ x ∧ y - x ^ n ∈ I) :
    Evaluates ψ n I P := by
  obtain ⟨U, hU, hx, _⟩ := exists_isAffineOpen_mem_and_subset
    (show P (closedPoint V) ∈ ⊤ from trivial)
  have hr : Set.range P ⊆ Set.range hU.fromSpec := by
    rw [hU.range_fromSpec]
    rintro _ ⟨t, rfl⟩
    exact ((specializes_closedPoint t).map P.continuous).mem_open U.isOpen hx
  obtain ⟨a, ha⟩ := Spec.map_surjective (IsOpenImmersion.lift hU.fromSpec P hr)
  have ha' : sp a.hom ≫ hU.fromSpec = P := by
    change Spec.map a ≫ hU.fromSpec = P
    rw [ha, IsOpenImmersion.lift_fac]
  have hc (x : Γ(X, U)) : ∃ y : V, (y : T) = δ (a.hom x) ∧ y - a.hom x ^ n ∈ I := by
    apply hval
    intro γ hγ
    apply fixes_eval hU.fromSpec a.hom x γ
    rwa [ha']
  let r := δ.comp (V.subtype.comp a.hom)
  have hrV (x : Γ(X, U)) : r x ∈ V.toSubring := by
    obtain ⟨y, hy, _⟩ := hc x
    exact show δ (a.hom x) ∈ V from hy ▸ y.property
  let b := r.codRestrict V.toSubring hrV
  refine ⟨Γ(X, U), inferInstance, hU.fromSpec, inferInstance, a.hom, b, ha', ?_, ?_⟩
  · have : IsDominant (sp V.subtype) :=
      ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical V.subtype).mpr (by
        rw [(RingHom.injective_iff_ker_eq_bot _).mp V.subtype_injective]
        exact bot_le)⟩
    apply ext_of_isDominant (sp V.subtype)
    have hb : V.subtype.comp b = δ.comp (V.subtype.comp a.hom) := rfl
    rw [← Category.assoc, ← sp_comp, hb, sp_comp, sp_comp, Category.assoc, Category.assoc,
      ha', hact, Category.assoc]
  · intro x
    obtain ⟨y, hy, hmem⟩ := hc x
    have he : b x = y := Subtype.ext hy.symm
    rwa [he]

#print axioms evaluates_of_generic_action
end TorsionFields.Geometry.CMModel.Wild
