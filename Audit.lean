import Universal

/-! Read the main claim with only mathlib notions in its statement.
The existential witness below is the fixed series of `Universal/Core.lean`
composed with the exponential. No field or extension enters its definition.
Run `lake env lean Audit.lean` after building the project. -/
set_option autoImplicit false

namespace Audit
open IntermediateField Module

theorem generation :
    ∃ G : ℂ → ℂ → ℂ,
      AnalyticOnNhd ℂ (fun z : ℂ × ℂ => G z.1 z.2) {z | ‖z.1‖ < 1} ∧
      (∀ X, Function.Periodic (G X) 1) ∧
      ∀ (K : Type) [Field K] [NumberField K] [Algebra K ℂ], ∃ x : K,
        ℚ⟮x⟯ = ⊤ ∧ ‖algebraMap K ℂ x‖ < 1 ∧
        let y : ℚ → ℂ := fun t => G (algebraMap K ℂ x) t
        (∀ t, FiniteDimensional K K⟮y t⟯ ∧ IsAbelianGalois K K⟮y t⟯) ∧
        ∀ (L : IntermediateField K ℂ) [FiniteDimensional K L] [IsAbelianGalois K L],
          ∃ N : ℕ, ∀ t : ℚ, N ≤ t.den →
            L ≤ K⟮y t⟯ ∧
            let z := Algebra.trace L L⟮y t⟯ (AdjoinSimple.gen L (y t)) / (finrank L L⟮y t⟯ : L)
            K⟮(z:ℂ)⟯ = L ∧ ∀ E : IntermediateField K L,
              ∃ b : Module.Basis (Gal(L/E)) E L, ∀ σ, b σ = σ z :=
  TorsionFields.rational_arguments

end Audit

#print Audit.generation
#print TorsionFields.Manuscript
#check TorsionFields.hilbert12_generation
#check TorsionFields.specialValues
#check TorsionFields.Ground.short_plan
#print axioms Audit.generation
#print axioms TorsionFields.rational_arguments
#print axioms TorsionFields.hilbert12_generation
#print axioms TorsionFields.specialValues
#print axioms TorsionFields.Five.example_verified
#print axioms OAI.NumberTheory.ExtendedRiemannHypothesis.dedekindZeta_criticalLine
#print axioms TorsionFields.Ground.short_plan
#print axioms TorsionFields.manuscript
