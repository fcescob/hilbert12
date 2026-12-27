import Universal.Five

noncomputable section
namespace TorsionFields.Five
open IntermediateField Polynomial

theorem finrank_K : Module.finrank ℚ K = 2 := by
  have hirr : Irreducible ((X : ℚ[X]) ^ 2 - C 3) := by
    apply X_pow_sub_C_irreducible_of_prime Nat.prime_two
    intro y hy
    exact Nat.prime_three.not_isSquare (Rat.isSquare_ofNat_iff.mp
      (show IsSquare (3 : ℚ) from ⟨y, by rw [← sq, hy]⟩))
  have he : aeval s ((X : ℚ[X]) ^ 2 - C 3) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C, map_ofNat, s_sq, sub_self]
  rw [K, adjoin.finrank s_int, ← minpoly.eq_of_irreducible_of_monic hirr he
    (monic_X_pow_sub_C _ (by decide)), natDegree_X_pow_sub_C]

theorem sqrtThree_sq : sqrtThree ^ 2 = 3 := by
  apply (algebraMap K ℂ).injective
  rw [map_pow, map_ofNat]
  exact s_sq

private lemma sqrt_bounds :
    (2 * 16384 * 37 - 37) / 700002 < Real.sqrt 3 ∧
    Real.sqrt 3 < (2 * 16384 * 37 + 37) / 700002 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

theorem X₀_eq : X₀ = ((2 * 16384 * 37 / (700002 * Real.sqrt 3 + 37) : ℝ) : ℂ) := by
  simp only [X₀, x, map_div₀, map_mul, map_ofNat, map_add, Complex.ofReal_div,
    Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rfl

theorem X₀_re_pos : 0 < X₀.re := by
  rw [X₀_eq, Complex.ofReal_re]
  positivity

theorem X₀_re_lt_one : X₀.re < 1 := by
  rw [X₀_eq, Complex.ofReal_re, div_lt_iff₀ (by positivity)]
  linarith only [sqrt_bounds.1]

theorem norm_X₀_lt_one : ‖X₀‖ < 1 := by
  have he : (X₀.re : ℂ) = X₀ := by rw [X₀_eq, Complex.ofReal_re]
  rw [← he, Complex.norm_real, Real.norm_eq_abs, abs_of_pos X₀_re_pos]
  exact X₀_re_lt_one

private lemma abs_sqrtThree (v : K →+* ℝ) : |v sqrtThree| = Real.sqrt 3 := by
  rw [← Real.sqrt_sq_eq_abs, ← map_pow, sqrtThree_sq, map_ofNat]

theorem x_conjugate_lt_neg_one (v : K →+* ℝ) (hv : v sqrtThree < 0) : v x < -1 := by
  have he := abs_sqrtThree v
  rw [abs_of_neg hv] at he
  have hd : 700002 * v sqrtThree + 37 < 0 := by linarith only [he, sqrt_bounds.1]
  simp only [x, map_div₀, map_mul, map_add, map_ofNat]
  rw [div_lt_iff_of_neg hd]
  linarith only [he, sqrt_bounds.2]

theorem adjoin_x : ℚ⟮x⟯ = ⊤ := by
  have hgen : ℚ⟮sqrtThree⟯ = ⊤ :=
    adjoin_eq_top_of_algebra ℚ _ (adjoin.powerBasis s_int).adjoin_gen_eq_top
  have hsolve : sqrtThree = (2 * 16384 * 37 / x - 37) / 700002 := by
    rw [x, div_div_cancel₀ (by norm_num : (2 * 16384 * 37 : K) ≠ 0)]
    ring
  refine top_unique (hgen ▸ adjoin_simple_le_iff.mpr ?_ : ⊤ ≤ ℚ⟮x⟯)
  rw [hsolve]
  exact div_mem (sub_mem (div_mem (mul_mem (mul_mem (ofNat_mem _ _) (ofNat_mem _ _))
    (ofNat_mem _ _)) (mem_adjoin_simple_self ℚ x)) (ofNat_mem _ _)) (ofNat_mem _ _)

theorem good_x : Good x := by
  refine ⟨adjoin_x, norm_X₀_lt_one, ?_⟩
  have h (v : K →+* ℝ) (hv : |v x| ≤ 1) : v sqrtThree = Real.sqrt 3 := by
    have hp : 0 ≤ v sqrtThree := by
      by_contra! hneg
      exact not_lt_of_ge (abs_le.mp hv).1 (x_conjugate_lt_neg_one v hneg)
    exact (abs_of_nonneg hp).symm.trans (abs_sqrtThree v)
  intro v w hv hw
  have he : v.toRatAlgHom = w.toRatAlgHom :=
    (adjoin.powerBasis s_int).algHom_ext ((h v hv).trans (h w hw).symm)
  exact congrArg AlgHom.toRingHom he

theorem block_eval (X T : ℂ) : block.eval X T = X * T / 16384 := by
  unfold Block.eval block
  norm_num [Fin.sum_univ_succ]
  ring

private lemma zeta_three : principal 3 = (-1 + Complex.I * s) / 2 := by
  unfold principal Hilbert12.TorsionSeparation.principal
  rw [show 2 * (Real.pi : ℂ) * Complex.I / (↑(3 : ℕ) : ℂ) =
      ((Real.pi - Real.pi / 3 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three,
    Real.sin_pi_div_three, s]
  push_cast
  ring

private lemma zeta_three_sq : principal 3 ^ 2 = (-1 - Complex.I * s) / 2 := by
  rw [zeta_three]
  linear_combination s ^ 2 / 4 * Complex.I_sq - s_sq / 4

private lemma u_complex : (u : ℂ) = 700002 + 37 * s / 3 := by
  change algebraMap K ℂ u = _
  simp only [u, map_add, map_div₀, map_mul, map_ofNat]
  rfl

theorem u_ne_zero : u ≠ 0 := by
  have hu : (u : ℂ) = ((700002 + 37 * Real.sqrt 3 / 3 : ℝ) : ℂ) := by
    rw [u_complex, s]
    push_cast
    rfl
  apply (map_ne_zero (algebraMap K ℂ)).mp
  change (u : ℂ) ≠ 0
  rw [hu]
  exact Complex.ofReal_ne_zero.mpr (by positivity)

private lemma u_scaled (z : ℂ) :
    (u : ℂ) * (1 + X₀ * z / 16384) = 700002 + 37 * s / 3 * (1 + 2 * z) := by
  have hx : X₀ = 2 * 16384 * 37 / (700002 * s + 37) := by
    rw [X₀_eq, s]
    push_cast
    rfl
  have hd : 700002 * s + 37 ≠ 0 := by
    rw [s, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_ofNat,
      ← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hu : (u : ℂ) = (700002 * s + 37) * s / 3 := by
    rw [u_complex]
    linear_combination -233334 * s_sq
  rw [mul_add, mul_one, hx]
  conv_lhs => rhs; rw [hu]
  rw [u_complex]
  field_simp
  ring

theorem scaled_one :
    (u : ℂ) * (1 + X₀ * principal 3 / 16384) = 700002 + Complex.I * 37 := by
  rw [u_scaled, zeta_three]
  linear_combination 37 * Complex.I / 3 * s_sq

theorem scaled_two :
    (u : ℂ) * (1 + X₀ * principal 3 ^ 2 / 16384) = 700002 - Complex.I * 37 := by
  rw [u_scaled, zeta_three_sq]
  linear_combination -37 * Complex.I / 3 * s_sq

end TorsionFields.Five
