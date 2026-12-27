import Universal.Budget
import Universal.CoordinateCoding

noncomputable section
namespace TorsionFields.Budget
open Module NumberField Polynomial Finset
open scoped Classical ComplexConjugate

variable {K : Type} [Field K] [NumberField K] {x : K} (A : Data x)

/-- Average the Lagrange interpolant at the conjugates of `D*x` with its
coefficientwise conjugate. Both give the prescribed table. -/
private lemma real_interpolation (v : (K →+* ℂ) → ℂ)
    (hv : ∀ φ, v (ComplexEmbedding.conjugate φ) = conj (v φ)) :
    ∃ b : ℕ → ℝ, ∀ φ : K →+* ℂ,
      ∑ i ∈ range (finrank ℚ K), (b i : ℂ) * φ ((A.D : K) * x)^i = v φ := by
  let node (φ : K →+* ℂ) := φ ((A.D : K) * x)
  have hn : Set.InjOn node ↑(univ : Finset (K →+* ℂ)) := by
    intro φ hφ ψ hψ h
    apply CoordinateCoding.primitive_inj A.gen hφ hψ
    simp only [node, map_mul, map_natCast] at h
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr A.Dpos.ne') h
  let p := Lagrange.interpolate univ node v
  have hd : p.natDegree < finrank ℚ K := by
    have h := Lagrange.degree_interpolate_le v hn
    rw [card_univ, Embeddings.card] at h
    exact (natDegree_le_iff_degree_le.mpr h).trans_lt (Nat.sub_lt finrank_pos zero_lt_one)
  have he (φ : K →+* ℂ) :
      ∑ i ∈ range (finrank ℚ K), p.coeff i * node φ ^ i = v φ := by
    rw [← eval_eq_sum_range' hd]
    exact Lagrange.eval_interpolate_at_node v hn (mem_univ φ)
  refine ⟨fun i => (p.coeff i).re, fun φ => ?_⟩
  have hc := congrArg (starRingEnd ℂ) (he (ComplexEmbedding.conjugate φ))
  have hnφ : node (ComplexEmbedding.conjugate φ) = conj (node φ) := rfl
  simp only [hnφ, hv, map_sum, map_mul, map_pow, starRingEnd_self_apply] at hc
  change ∑ i ∈ range (finrank ℚ K), ((p.coeff i).re : ℂ) * node φ ^ i = v φ
  simp_rw [Complex.re_eq_add_conj, div_mul_eq_mul_div, add_mul]
  rw [← sum_div, sum_add_distrib, he, hc]
  ring

private lemma integral_near (v : (K →+* ℂ) → ℂ)
    (hv : ∀ φ, v (ComplexEmbedding.conjugate φ) = conj (v φ)) :
    ∃ z : K, IsIntegral ℤ z ∧ ∀ φ : K →+* ℂ,
      ‖φ z - v φ‖ ≤ (finrank ℚ K : ℝ) * (A.H : ℝ)^(finrank ℚ K - 1) := by
  obtain ⟨b, hb⟩ := real_interpolation A v hv
  refine ⟨∑ i ∈ range (finrank ℚ K), (⌊b i⌋ : K) * ((A.D : K) * x)^i,
    IsIntegral.sum _ (fun i _ => (isIntegral_intCast _).mul (A.integral.pow i)), ?_⟩
  intro φ
  rw [map_sum, ← hb φ, ← sum_sub_distrib]
  calc
    _ ≤ ∑ _i ∈ range (finrank ℚ K), (A.H : ℝ)^(finrank ℚ K - 1) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
      rw [map_mul, map_intCast, map_pow, ← sub_mul, norm_mul, norm_pow]
      have hr : ‖(⌊b i⌋ : ℂ) - (b i : ℂ)‖ ≤ 1 := by
        rw [norm_sub_rev, ← Complex.ofReal_intCast, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs]
        exact (abs_of_nonneg (Int.fract_nonneg _)).trans_le (Int.fract_lt_one _).le
      refine (mul_le_of_le_one_left (by positivity) hr).trans ?_
      refine (pow_le_pow_left₀ (norm_nonneg _) (A.house φ) i).trans ?_
      have hH : (1 : ℝ) ≤ A.H := by exact_mod_cast (show 1 ≤ A.H from le_trans (by decide) A.Htwo)
      exact pow_le_pow_right₀ hH (Nat.le_sub_one_of_lt (mem_range.mp hi))
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

/-- Round the scaled table using powers of the integral element `D*x`, then
divide by the dyadic scale. No lower bound on the level is required. -/
theorem one_coordinate (m J : ℕ) : OneCoordinate A m J := by
  intro v hv
  let n := 3 * J / m
  obtain ⟨z, hz, he⟩ := integral_near A (fun φ => (2 : ℂ)^n * v φ)
    (by intro φ; simp only [hv, map_mul, map_pow, map_ofNat])
  refine ⟨z / (2 : K)^n, ?_, ?_⟩
  · rw [mul_div_cancel₀ _ (pow_ne_zero n (by norm_num : (2 : K) ≠ 0))]
    exact hz
  intro φ
  rw [map_div₀, map_pow, map_ofNat, div_sub' (pow_ne_zero n (by norm_num : (2 : ℂ) ≠ 0)),
    norm_div, norm_pow, Complex.norm_ofNat]
  exact div_le_div_of_nonneg_right (he φ) (by positivity)

end TorsionFields.Budget
