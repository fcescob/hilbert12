import Research.Geometry.WildEvaluationBasic
import Research.Geometry.CMEvaluationFrob

/-! Integral evaluation of arithmetic Frobenius at a point fixed by local units. -/
noncomputable section
namespace TorsionFields.Geometry.CMModel.Wild
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField ReturnComparison IsLocalRing

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {X : Scheme.{0}}

/-- The arithmetic action on the generic point gives congruences in the
full extended ideal, even if the valuation ring is ramified over `v`.
No chosen lift of Frobenius is required to preserve the valuation ring. -/
theorem evaluates_of_recK (π : X ⟶ Base K) [IsSeparated π] (ψ : X ⟶ X)
    (v : Place K) {V : ValuationSubring ℂ}
    (hv : RingHom.ker ((residue V).comp (integerEmbedding V (algebraMap K ℂ))) = v.asIdeal)
    (P : Spec (.of V) ⟶ X) (_hP : P ≫ π = sp (integerEmbedding V (algebraMap K ℂ)))
    (hunit : ∀ (γ : Gal(ℂ/K)) (u : (v.adicCompletion K)ˣ),
      u ∈ (v.adicCompletionIntegers K).units →
      γ.restrictNormal (KAb K) = recK K (IdeleGroup.finitePlaceIdele v u) →
      sp γ.toRingHom ≫ sp V.subtype ≫ P = sp V.subtype ≫ P)
    (δ : Gal(ℂ/K)) (hδ : δ.restrictNormal (KAb K) = recK K (IdeleGroup.finitePrimeIdele v))
    (hact : sp δ.toRingHom ≫ sp V.subtype ≫ P = (sp V.subtype ≫ P) ≫ ψ) :
    Evaluates ψ (norm v) (v.asIdeal.map (integerEmbedding V (algebraMap K ℂ))) P := by
  have : X.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← terminal.comp_from π]
    infer_instance
  refine evaluates_of_generic_action P ψ _ _ δ.toRingHom hact fun x hx ↦ ?_
  exact evaluation_frob hv x (fun γ u hu hγ ↦ hx γ.toRingHom (hunit γ u hu hγ)) hδ

#print axioms evaluates_of_recK
end TorsionFields.Geometry.CMModel.Wild
