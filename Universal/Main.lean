import Universal.Coverage
import Universal.Result
import Universal.OrbitPolynomial

/-! The qualitative theorem and the effective threshold once the first covered
level is known. The a priori bound without any coverage search is separate. -/
noncomputable section
namespace TorsionFields
open IntermediateField

/-- The signed statement, with the full arithmetic input discharged. -/
theorem specialization {K : Type} [Field K] [NumberField K] [Algebra K ℂ] (x : K)
    (hgen : ℚ⟮x⟯ = ⊤) (hx : ‖algebraMap K ℂ x‖ < 1) : Result x hx :=
  (coverage hgen hx).result hx

/-- One point independent of the extension works for the entire maximal abelian field. -/
theorem universal_generation (K : Type) [Field K] [NumberField K] [Algebra K ℂ] :
    ∃ x : K, Unrestricted x := by
  obtain ⟨x,hx⟩ := exists_good K
  exact ⟨x,(specialization x hx.1 hx.2.1).unrestricted hx⟩

/-- Direct statement using only the actual value, field, trace and normality
notions. The same choice of x precedes the universal quantifier over L. -/
theorem hilbert12_generation (K : Type) [Field K] [NumberField K] [Algebra K ℂ] :
    ∃ x : K, Good x ∧ generated K x = KAb K ∧
      ∀ (L : IntermediateField K ℂ) [FiniteDimensional K L] [IsAbelianGalois K L],
      ∃ N : ℕ, ∀ n ≥ N, ∀ q : ℂ, IsPrimitiveRoot q n →
        L ≤ K⟮F (algebraMap K ℂ x) q⟯ ∧
        CompletelyNormal L (tracePoint L (F (algebraMap K ℂ x) q)) := by
  obtain ⟨x,h⟩ := universal_generation K
  refine ⟨x,h.good,h.generation,fun L _ _ => ?_⟩
  obtain ⟨N,hN⟩ := (h.all_targets L).all_large
  exact ⟨N,fun n hn q hq => ⟨(hN n hn q hq).1,(hN n hn q hq).2.1⟩⟩

#print axioms specialization
#print axioms hilbert12_generation
end TorsionFields
