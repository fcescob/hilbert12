import Research.Combined.Transitions
import Universal.ActualTrace
import Universal.Artin

noncomputable section
namespace TorsionFields.Combined
open Hilbert12 IntermediateField
open scoped Classical TorsionFields.Ray

variable {K : Type} [Field K] [Algebra K ℂ]

/-- Translating the embeddings of `L(z)` by one lift of `g` gives all values
of the lifts on `z`, without multiplicity since `z` generates the extension. -/
private theorem mean_of_lifts (L : IntermediateField K ℂ) [Normal K L]
    {z : ℂ} (hz : IsAlgebraic K z) (g : Gal(L/K)) {s : Set ℂ}
    (hs : ∀ y, y ∈ s ↔ ∃ σ : Gal(ℂ/K), AlgEquiv.restrictNormalHom L σ = g ∧ σ z = y) :
    distinctMean s = projected L z g ∧ s.Finite := by
  obtain ⟨τ, rfl⟩ := complex_restrict_surjective L g
  have : FiniteDimensional L L⟮z⟯ := adjoin.finiteDimensional (hz.tower_top L).isIntegral
  let f := fun φ : L⟮z⟯ →ₐ[L] ℂ => τ (φ (AdjoinSimple.gen L z))
  have hf : Function.Injective f := by
    intro φ ψ he
    apply adjoin_algHom_ext L
    rintro x (rfl : x = z)
    exact τ.injective he
  have hr : s = Set.range f := by
    ext y
    rw [hs]
    constructor
    · rintro ⟨σ, hσ, rfl⟩
      have hfix := (AlgEquiv.restrictNormal_eq_one_iff L (τ⁻¹ * σ)).mp (by
        change AlgEquiv.restrictNormalHom L (τ⁻¹ * σ) = 1
        rw [map_mul, map_inv, hσ, inv_mul_cancel])
      let ψ : ℂ →ₐ[L] ℂ :=
        { (τ⁻¹ * σ).toAlgHom.toRingHom with commutes' := fun a => hfix a a.property }
      exact ⟨ψ.comp L⟮z⟯.val, τ.apply_symm_apply (σ z)⟩
    · rintro ⟨φ, rfl⟩
      obtain ⟨σ, hσ⟩ := exists_complex_aut_between L⟮z⟯.val φ
      have hfix : AlgEquiv.restrictNormalHom L (σ.restrictScalars K) = 1 :=
        (AlgEquiv.restrictNormal_eq_one_iff L _).mpr fun a ha => σ.commutes (⟨a, ha⟩ : L)
      refine ⟨τ * σ.restrictScalars K, ?_, congrArg τ (hσ (AdjoinSimple.gen L z))⟩
      rw [map_mul, hfix, mul_one]
  rw [hr]
  refine ⟨?_, Set.finite_range f⟩
  rw [distinctMean, finsum_mem_range hf, finsum_eq_sum_of_fintype,
    Set.ncard_range_of_injective hf, Nat.card_eq_fintype_card, AlgHom.card,
    projected, AlgEquiv.restrictNormalHom_apply]
  change _ = τ (algebraMap L ℂ (Algebra.trace L L⟮z⟯ (AdjoinSimple.gen L z) / _))
  rw [map_div₀ (algebraMap L ℂ), trace_eq_sum_embeddings, map_natCast,
    map_div₀, map_sum, map_natCast]

/-- A component described by a ray class has finite support and its distinct
mean is the corresponding Artin translate of the normalized trace. -/
theorem beam_eq_projected_and_fiber_finite [NumberField K] (m : Modulus K)
    {z : ℂ} (hz : IsAlgebraic K z) (A : PrimeTo m)
    (hh : ∀ y, Hit m z A.val y ↔
      ∃ σ : Gal(ℂ/K), Ray.classOf m σ = idealClass m A ∧ σ z = y) :
    beam m z A.val = projected (ray m) z ((cft K).artin m A) ∧ (fiber m z A.val).Finite := by
  refine mean_of_lifts (ray m) hz ((cft K).artin m A) (s := fiber m z A.val) fun y => ?_
  rw [show y ∈ fiber m z A.val ↔ _ from hh y]
  refine exists_congr fun σ => and_congr_left' ?_
  rw [← ((cft K).artinEquiv m).injective.eq_iff, Ray.artin_classOf]
  rfl

end TorsionFields.Combined
