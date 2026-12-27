import Universal.Main

/-! A statement which can be read using only Lean and mathlib definitions.
The analytic witness is the periodic specialization of the literal series.
The denominator is the reduced positive denominator, including for negative
and integral arguments. -/
namespace TorsionFields
open IntermediateField Complex Module

theorem rational_arguments :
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
              ∃ b : Module.Basis (Gal(L/E)) E L, ∀ σ, b σ = σ z := by
  refine ⟨periodicValue,?_,periodic_F_exp,fun K _ _ _ => ?_⟩
  · intro z hz
    have ha : AnalyticAt ℂ (fun t : ℂ × ℂ => (t.1, exp (2 * Real.pi * I * t.2))) z :=
      analyticAt_fst.prod (analyticAt_const.mul analyticAt_snd).cexp
    exact (analyticOnNhd_F (z.1, exp (2 * Real.pi * I * z.2)) ⟨hz,exp_ne_zero _⟩).comp_of_eq ha rfl
  obtain ⟨x,hx,_,hall⟩ := hilbert12_generation K
  refine ⟨x,hx.1,hx.2.1,fun t => ?_,fun L _ _ => ?_⟩
  · have ht : exp (2 * Real.pi * I * t) ∈ torsion := ⟨t.den,t.den_pos,(isPrimitiveRoot_exp_rat t).pow_eq_one⟩
    exact finite_abelian_of_complex_commute (isAlgebraic_F x hx.2.1 ht) (commute_F x hx.2.1 ht)
  · obtain ⟨N,hN⟩ := hall L
    refine ⟨N,fun t ht => ?_⟩
    obtain ⟨hle,hn⟩ := hN _ ht _ (isPrimitiveRoot_exp_rat t)
    exact ⟨hle,hn.adjoin_conjugate 1,hn⟩

#print axioms rational_arguments
end TorsionFields
