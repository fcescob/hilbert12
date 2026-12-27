import Research.Geometry.DerivationFree
import Research.Geometry.EtaleCriterionConnection
import Research.Geometry.EtaleCriterionGeneric
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.LocallyFree
import Mathlib.RingTheory.LocalProperties.FinitePresentation
import Mathlib.RingTheory.Smooth.Fiber

/-! A generically separable finite domain extension is étale if a family of
derivations making the base differentially simple extends to the source.
The base need not be local or Noetherian. -/

namespace TorsionFields.Geometry.EtaleCriterion

-- Over a domain every stalk of a finite flat module has the same rank as the
-- generic stalk, so the module is free on a cover by principal opens.
private lemma finitePresentation_of_finite_flat {A M : Type*} [CommRing A] [IsDomain A]
    [AddCommGroup M] [Module A M] [Module.Finite A M] [Module.Flat A M] :
    Module.FinitePresentation A M := by
  let s := {a : A | Module.Free (Localization.Away a) (LocalizedModule.Away a M)}
  have hs : Ideal.span s = ⊤ := by
    by_contra hn
    obtain ⟨m, hm, le⟩ := Ideal.exists_le_maximal _ hn
    obtain ⟨a, ha, hf⟩ := Module.Free.away_of_finite_of_flat_of_rankAtStalk_constant M m
      fun p _ => (Module.rankAtStalk_eq_of_le_of_finite_of_flat' M (bot_le : ⊥ ≤ p)).symm.trans
        (Module.rankAtStalk_eq_of_le_of_finite_of_flat' M (bot_le : ⊥ ≤ m))
    exact ha (le (Ideal.subset_span (show a ∈ s from hf)))
  refine Module.FinitePresentation.of_localizationSpan s hs fun a => ?_
  have : Module.Free (Localization.Away a.val) (LocalizedModule.Away a.val M) := a.property
  exact Module.finitePresentation_of_projective _ _

variable {k A B ι : Type*} [CommRing k] [CommRing A] [CommRing B] [Algebra A B] [Algebra k B]
  (D : ι → A → A)
  (hs : ∀ I : Ideal A, (∀ i a, a ∈ I → D i a ∈ I) → I ≠ ⊤ → I = ⊥)
  (δ : ι → Derivation k B B)
  (hδ : ∀ i a, δ i (algebraMap A B a) = algebraMap A B (D i a))

include hs hδ

/-- The extension is injective: its kernel is a proper differential ideal. -/
theorem injective_of_derivations [Nontrivial B] : Function.Injective (algebraMap A B) := by
  apply (RingHom.injective_iff_ker_eq_bot _).mpr
  refine hs _ ?_ (RingHom.ker_ne_top _)
  intro i a ha
  rw [RingHom.mem_ker] at ha ⊢
  rw [← hδ, ha, map_zero]

/-- The induced connection makes the annihilator of relative differentials a
stable ideal. A nonzero common annihilator thus kills the entire module. -/
theorem unramified_of_annihilator (ht : ∃ a : A, a ≠ 0 ∧ ∀ ω : Ω[B⁄A], a • ω = 0) :
    Algebra.FormallyUnramified A B :=
  ⟨DerivationFree.subsingleton_of_connection D hs (fun i => connection (hδ i))
    (fun i => connection_smul_base (hδ i)) ht⟩

variable [IsDomain A] [Module.Finite A B]

/-- The connection on `B` supplies flatness, while the connection on
`Ω[B⁄A]` supplies formal unramifiedness. -/
theorem etale_of_annihilator (ht : ∃ a : A, a ≠ 0 ∧ ∀ ω : Ω[B⁄A], a • ω = 0) :
    Algebra.Etale A B := by
  have : Module.Flat A B := DerivationFree.flat_of_connection D hs
    (fun i => (δ i).toLinearMap.toAddMonoidHom) (fun i => derivation_smul_base (hδ i))
  have : Module.FinitePresentation A B := finitePresentation_of_finite_flat
  have := unramified_of_annihilator D hs δ hδ ht
  exact Algebra.Etale.of_formallyUnramified_of_flat

variable [IsDomain B]

section FractionFields
variable (K L : Type*) [Field K] [Field L] [Algebra A K] [Algebra A L] [Algebra B L]
  [Algebra K L] [IsScalarTower A K L] [IsScalarTower A B L] [IsFractionRing A K]
  [IsFractionRing B L] [Algebra.IsSeparable K L]
include K L

/-- A generically separable finite extension of domains with compatible
derivations over a differentially simple base is étale. -/
theorem etale_of_separable : Algebra.Etale A B :=
  etale_of_annihilator D hs δ hδ (exists_annihilator_of_separable A B K L)

theorem formallyEtale_of_separable : Algebra.FormallyEtale A B :=
  (etale_of_separable D hs δ hδ K L).formallyEtale
end FractionFields

/-- In characteristic zero, extension of the derivations by itself suffices. -/
theorem etale_of_charZero [CharZero A] : Algebra.Etale A B := by
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr
    (injective_of_derivations D hs δ hδ)
  exact etale_of_annihilator D hs δ hδ (exists_annihilator_of_charZero A B)

#print axioms etale_of_separable
#print axioms formallyEtale_of_separable
#print axioms etale_of_charZero
end TorsionFields.Geometry.EtaleCriterion
