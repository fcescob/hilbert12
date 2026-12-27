import Research.Geometry.CMEvaluationFrobLocal
import Research.Geometry.CMUnitFrob

noncomputable section
namespace TorsionFields.Geometry.CMModel
open IsLocalRing

/-- A coordinate fixed by all lifts of local unit symbols satisfies arithmetic
Frobenius modulo the extended base prime, not merely in the residue field. -/
theorem evaluation_frob {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    {v : Place K} {V : ValuationSubring ℂ}
    (hv : RingHom.ker ((residue V).comp (integerEmbedding V (algebraMap K ℂ))) = v.asIdeal)
    (x : V) (fixed : ∀ γ : Gal(ℂ/K), ∀ u : (v.adicCompletion K)ˣ,
      u ∈ (v.adicCompletionIntegers K).units →
      γ.restrictNormal (KAb K) = recK K (IdeleGroup.finitePlaceIdele v u) → γ x = x)
    {δ : Gal(ℂ/K)} (hδ : δ.restrictNormal (KAb K) = recK K (IdeleGroup.finitePrimeIdele v)) :
    ∃ y : V, (y : ℂ) = δ x ∧ y - x ^ norm v ∈ v.asIdeal.map (integerEmbedding V (algebraMap K ℂ)) := by
  obtain ⟨H, _, _, _, hx, hf⟩ := exists_unramified_frob_of_local_units v fixed hδ
  exact evaluation_frob_of_unramified hv x hx hf

#print axioms evaluation_frob

end TorsionFields.Geometry.CMModel
