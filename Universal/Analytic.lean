import Universal.Automorphisms
import Universal.Cone
import Universal.Holomorphic
import Universal.GermTaylor
import Universal.Transcendence

/-! A closed analytic statement, including the normalization of every mixed Taylor
coefficient and the precise transcendence assertion for every fixed base point. -/

noncomputable section
namespace TorsionFields
open Complex Finset

theorem rational_fixed (z : ℂ) (ha : IsAlgebraic ℚ z) (hf : ∀ σ : Gal(ℂ/ℚ), σ z = z) :
    ∃ r : ℚ, (r : ℂ) = z := by
  have hz : z ∈ (⊥ : IntermediateField ℚ ℂ) :=
    (mem_iff_fixed_complex _ ha).mpr fun σ _ => hf σ
  simpa only [IntermediateField.mem_bot, Set.mem_range, eq_ratCast] using hz

structure AnalyticConclusion : Prop where
  holomorphic : AnalyticOnNhd ℂ (fun z : ℂ × ℂ × ℂ => germ z.1 z.2.1 z.2.2) domain
  atOne : AnalyticOnNhd ℂ (fun z : ℂ × ℂ => F z.1 z.2) {z | ‖z.1‖ < 1 ∧ z.2 ≠ 0}
  path : Set.range slitPath ⊆ slit
  branch : bit 0 = 1 ∧ bit 1 = I ∧ ∀ w ∈ slit, bit w ^ 2 = 1 - 2*w
  convergence : SummableLocallyUniformlyOn
    (fun k (z : ℂ × ℂ × ℂ) => term k z.1 z.2.1 z.2.2) domain
  tail : ∀ (N : ℕ) {X w q : ℂ}, ‖X‖ < 1 → w ∈ slit → ∀ {R : ℝ}, 1 ≤ R →
    ‖q‖ ≤ R → ‖q⁻¹‖ ≤ R →
      ‖germ X q w - (2 + q + ∑ k ∈ range N, term k X q w)‖ ≤ 2 * termMajorant R N
  rational : ∀ i j k : ℕ,
    iteratedDeriv i (fun X => iteratedDeriv k (fun w => iteratedDeriv j
      (fun q => germ X q w) 1) 0) 0 / ((i.factorial : ℂ) * j.factorial * k.factorial) ∈
      Set.range (algebraMap ℚ ℂ)
  entire : ∀ X : ℂ, ‖X‖ < 1 →
    AnalyticOnNhd ℂ (fun z : ℂ => F X (exp (2 * Real.pi * I * z))) Set.univ
  periodic : ∀ X : ℂ, Function.Periodic (fun z : ℂ => F X (exp (2 * Real.pi * I * z))) 1
  transcendental : ∀ X : ℂ, ‖X‖ < 1 → ∀ P : Polynomial (Polynomial ℂ), P ≠ 0 →
    ∃ q : ℂ, q ≠ 0 ∧ P.eval₂ (Polynomial.evalRingHom q) (F X q) ≠ 0

theorem analytic_conclusion : AnalyticConclusion where
  holomorphic := analyticOnNhd_germ
  atOne := analyticOnNhd_F
  path := slitPath_range
  branch := ⟨bit_zero, bit_one, fun _ hw => bit_sq hw⟩
  convergence := summableLocallyUniformlyOn_term
  tail := fun N _ _ _ hx hw _ hR hq hi => germ_remainder_le N hx hw hR hq hi
  rational := germ_taylor_rational rational_fixed summableLocallyUniformlyOn_term
  entire := fun _ hx => analyticOnNhd_F_exp hx
  periodic := periodic_F_exp
  transcendental := fun _ hx => F_transcendental (fun _ hk => norm_B_lower hk hx)
    (fun _ hk => norm_B_upper hk hx) (fun q hq => (analyticOnNhd_F_right hx q hq).differentiableAt)

#print axioms analytic_conclusion
end TorsionFields
