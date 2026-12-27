import Universal.Forms

noncomputable section
open Finset Filter Polynomial
open scoped Classical Topology
namespace TorsionFields
namespace Transcendence

/-- Root bound without division by the leading coefficient. In particular it works
also at specializations where the degree drops. -/
private theorem root_bound {P : Polynomial (Polynomial ℂ)} {z y : ℂ}
    (h : P.eval₂ (evalRingHom z) y = 0) :
    ‖P.leadingCoeff.eval z‖ * ‖y‖ ≤ ∑ i ∈ range (P.natDegree + 1), ‖(P.coeff i).eval z‖ := by
  rw [sum_range_succ, coeff_natDegree]
  rcases le_total ‖y‖ 1 with hy | hy
  · exact (mul_le_of_le_one_right (norm_nonneg _) hy).trans
      (le_add_of_nonneg_left (sum_nonneg fun _ _ => norm_nonneg _))
  rw [eval₂_eq_sum_range, sum_range_succ, coeff_natDegree, add_eq_zero_iff_eq_neg] at h
  simp only [coe_evalRingHom] at h
  have hy' : 0 < ‖y‖ := zero_lt_one.trans_le hy
  refine le_add_of_le_of_nonneg ?_ (norm_nonneg _)
  apply le_of_mul_le_mul_right _ (pow_pos hy' P.natDegree)
  calc
    _ = ‖P.leadingCoeff.eval z * y ^ P.natDegree‖ * ‖y‖ := by rw [norm_mul, norm_pow]; ring
    _ = ‖∑ i ∈ range P.natDegree, (P.coeff i).eval z * y ^ i‖ * ‖y‖ := by rw [h, norm_neg]
    _ ≤ (∑ i ∈ range P.natDegree, ‖(P.coeff i).eval z * y ^ i‖) * ‖y‖ := by
      gcongr; exact norm_sum_le _ _
    _ ≤ _ := by
      rw [sum_mul, sum_mul]
      refine sum_le_sum fun i hi => ?_
      rw [norm_mul, norm_pow, mul_assoc, ← pow_succ]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy (mem_range.mp hi)) (norm_nonneg _)

/-- An algebraic function holomorphic away from zero has at most a pole at zero.
No regularity of its assigned value at zero is required. -/
theorem pole_of_relation {f : ℂ → ℂ} (hf : ∀ z, z ≠ 0 → DifferentiableAt ℂ f z)
    {P : Polynomial (Polynomial ℂ)} (hP : P ≠ 0)
    (h : ∀ z, z ≠ 0 → P.eval₂ (evalRingHom z) (f z) = 0) :
    ∃ m : ℕ, ∀ n : ℕ, m < n → Differentiable ℂ (fun z => z^n * f z) := by
  obtain ⟨Q, hQ, hQ0⟩ := P.leadingCoeff.exists_eq_pow_rootMultiplicity_mul_and_not_dvd
    (leadingCoeff_ne_zero.mpr hP) 0
  rw [dvd_iff_isRoot, IsRoot.def] at hQ0
  let m := P.leadingCoeff.rootMultiplicity 0
  have hlead (z : ℂ) : P.leadingCoeff.eval z = z^m * Q.eval z := by
    conv_lhs => rw [hQ]
    simp [m]
  refine ⟨m, ?_⟩
  intro n hn
  have hd (z : ℂ) (hz : z ≠ 0) : DifferentiableAt ℂ (fun w => w^n * f w) z :=
    (differentiableAt_id.pow n).mul (hf z hz)
  intro z
  by_cases hz : z = 0
  · subst z
    apply (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
      (f := fun z : ℂ => z^n * f z) (eventually_mem_nhdsWithin.mono hd) _).differentiableAt
    let b := fun z : ℂ => ∑ i ∈ range (P.natDegree + 1), ‖(P.coeff i).eval z‖
    let g := fun z : ℂ => ‖z‖^(n - m) * b z / ‖Q.eval z‖
    have hg : ContinuousAt g 0 := by
      have hb : Continuous b := by unfold b; fun_prop
      exact (((continuous_norm.pow _).mul hb).continuousAt).div
        Q.continuous.norm.continuousAt (norm_ne_zero_iff.mpr hQ0)
    have hg0 : g 0 = 0 := by simp [g, zero_pow (Nat.sub_pos_of_lt hn).ne']
    rw [ContinuousAt, zero_pow (by omega : n ≠ 0), zero_mul]
    have hlim : Tendsto g (𝓝 0) (𝓝 0) := hg0 ▸ hg.tendsto
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [Q.continuous.continuousAt.eventually_ne hQ0] with z hz
    by_cases h0 : z = 0
    · subst z
      simp [zero_pow (by omega : n ≠ 0), hg0]
    have hb : ‖P.leadingCoeff.eval z‖ * ‖f z‖ ≤ b z := root_bound (h z h0)
    rw [hlead, norm_mul, norm_pow] at hb
    apply (le_div_iff₀ (norm_pos_iff.mpr hz)).mpr
    rw [norm_mul, norm_pow]
    calc
      _ = ‖z‖^(n - m) * (‖z‖^m * ‖Q.eval z‖ * ‖f z‖) := by
        rw [show ‖z‖^n = ‖z‖^(n - m) * ‖z‖^m by rw [← pow_add, Nat.sub_add_cancel hn.le]]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)
  exact hd z hz

end Transcendence
end TorsionFields
