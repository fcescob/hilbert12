import Universal.Grid

/-! Compression of a single coordinate in the integer grid. We interpolate the
rapidly decaying errors directly, but shift the nonzero limits to high powers
of `X`. The resulting complex polynomial can be rounded modulo one fixed
integral equation for the primitive element. -/

noncomputable section
namespace TorsionFields
open Filter Finset Polynomial NumberField
open scoped Classical Topology

variable {K : Type} [Field K] [NumberField K]

namespace CoordinateCoding

def mass (p : ℂ[X]) : ℝ := ∑ i ∈ p.support, ‖p.coeff i‖

lemma sum_le_mass (p : ℂ[X]) (s : Finset ℕ) :
    ∑ i ∈ s, ‖p.coeff i‖ ≤ mass p := by
  have h : ∀ i ∈ s, ‖p.coeff i‖ ≠ 0 → i ∈ p.support := fun i _ hi =>
    mem_support_iff.mpr (norm_ne_zero_iff.mp hi)
  rw [← sum_filter_of_ne h]
  exact sum_le_sum_of_subset_of_nonneg (fun _ hi => (mem_filter.mp hi).2)
    (fun _ _ _ => norm_nonneg _)

private lemma coeff_le_mass (p : ℂ[X]) (i : ℕ) : ‖p.coeff i‖ ≤ mass p := by
  simpa using sum_le_mass p {i}

private lemma shifted_coeff_le_mass (p : ℂ[X]) (n i : ℕ) :
    ‖(p * X ^ n).coeff i‖ ≤ mass p := by
  rw [coeff_mul_X_pow']
  split
  · exact coeff_le_mass p _
  · rw [norm_zero]
    exact (norm_nonneg _).trans (coeff_le_mass p 0)

/-- The factor on the shifted Lagrange polynomial. Writing the inverse
power with exponent `k` keeps the convergence calculation independent of
natural-number subtraction. -/
private def moved (z a : ℂ) (d k : ℕ) : ℂ := a * z ^ d * (z⁻¹) ^ k

private lemma moved_eval {z a : ℂ} (ha : ‖z‖ ≤ 1 → a = 0) {d k : ℕ} (hk : d ≤ k) :
    moved z a d k * z ^ (k - d) = a := by
  by_cases hz : z = 0
  · simp [moved, ha (by simp [hz])]
  calc
    _ = a * (z ^ d * z ^ (k - d)) * (z⁻¹) ^ k := by unfold moved; ring
    _ = a := by rw [← pow_add, Nat.add_sub_of_le hk, inv_pow, mul_inv_cancel_right₀ (pow_ne_zero _ hz)]

private lemma moved_decay {z a : ℂ} (ha : ‖z‖ ≤ 1 → a = 0) (d : ℕ) :
    Tendsto (fun k : ℕ => (k : ℝ)^4 * ‖moved z a d k‖) atTop (𝓝 0) := by
  by_cases hz : ‖z‖ ≤ 1
  · simp [moved, ha hz]
  have h := tendsto_pow_const_mul_const_pow_of_lt_one 4 (inv_nonneg.mpr (norm_nonneg z))
    (inv_lt_one_of_one_lt₀ (lt_of_not_ge hz))
  simpa only [moved, norm_mul, norm_pow, norm_inv, mul_zero, mul_left_comm, mul_assoc]
    using h.const_mul ‖a * z^d‖

lemma primitive_inj {x : K} (hx : IntermediateField.adjoin ℚ ({x} : Set K) = ⊤) :
    Set.InjOn (fun φ : K →+* ℂ => φ x) ↑(univ : Finset (K →+* ℂ)) := by
  intro φ _ ψ _ h
  apply (RingHom.equivRatAlgHom K ℂ).injective
  apply AlgHom.ext_of_adjoin_eq_top (IntermediateField.adjoin_eq_top_iff.mp hx)
  rintro _ (rfl : _ = x)
  exact h

/-- Interpolate the errors in low degrees. Each nonzero limiting value is
at a node outside the closed unit disk, so its shifted term also has small
coefficients, uniformly in the coefficient index. -/
private lemma small_interpolant {x : K} (hx : IntermediateField.adjoin ℚ ({x} : Set K) = ⊤)
    {y : ℕ → K} (hs : SmallCoord x y) :
    ∃ b : ℕ → ℝ, Tendsto (fun k : ℕ => (k : ℝ)^4 * b k) atTop (𝓝 0) ∧
      ∀ k ≥ Module.finrank ℚ K, ∃ B : ℂ[X], B.natDegree ≤ k ∧
        (∀ φ : K →+* ℂ, B.eval (φ x) = φ (y k)) ∧ ∀ i, ‖B.coeff i‖ ≤ b k := by
  choose a ha hrap using hs
  let d := Module.finrank ℚ K
  let L := Lagrange.basis univ (fun φ : K →+* ℂ => φ x)
  let e (φ : K →+* ℂ) (k : ℕ) :=
    (‖φ (y k) - a φ‖ + ‖moved (φ x) (a φ) d k‖) * mass (L φ)
  refine ⟨fun k => ∑ φ, e φ k, ?_, ?_⟩
  · have he (φ : K →+* ℂ) : Tendsto (fun k : ℕ => (k : ℝ)^4 * e φ k) atTop (𝓝 0) := by
      have hr : Tendsto (fun k : ℕ => (k : ℝ)^4 * ‖φ (y k) - a φ‖) atTop (𝓝 0) := by
        unfold Rapid at hrap
        simpa only [norm_mul, norm_pow, Complex.norm_natCast, norm_zero] using (hrap φ).norm
      simpa only [e, ← mul_assoc, mul_add, add_zero, zero_mul] using
        (hr.add (moved_decay (ha φ) d)).mul_const (mass (L φ))
    simpa only [Finset.mul_sum, sum_const_zero] using
      tendsto_finsetSum (a := fun _ => (0 : ℝ)) univ (fun φ _ => he φ)
  intro k hk
  let T (φ : K →+* ℂ) := C (φ (y k) - a φ) * L φ +
    C (moved (φ x) (a φ) d k) * (L φ * X ^ (k - d))
  refine ⟨∑ φ, T φ, natDegree_sum_le_of_forall_le _ _ ?_, ?_, ?_⟩
  · intro φ hφ
    have hl : (L φ).natDegree ≤ d := by
      unfold L
      rw [Lagrange.natDegree_basis (primitive_inj hx) hφ, card_univ, Embeddings.card]
      exact Nat.sub_le _ _
    refine (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (hl.trans hk))
      ((natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)))
    rw [natDegree_X_pow]
    exact (Nat.add_le_add_right hl _).trans_eq (Nat.add_sub_of_le hk)
  · intro φ
    rw [eval_finsetSum, sum_eq_single_of_mem φ (mem_univ _)]
    · simp only [T, L, eval_add, eval_mul, eval_C, eval_pow, eval_X,
        Lagrange.eval_basis_self (primitive_inj hx) (mem_univ φ), mul_one, one_mul,
        moved_eval (d := d) (ha φ) hk, sub_add_cancel]
    · intro ψ _ hψ
      simp [T, L, Lagrange.eval_basis_of_ne (v := fun ψ : K →+* ℂ => ψ x) hψ (mem_univ φ)]
  · intro i
    rw [finsetSum_coeff]
    refine (norm_sum_le _ _).trans (sum_le_sum fun φ _ => ?_)
    unfold T e
    rw [coeff_add, coeff_C_mul, coeff_C_mul, add_mul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (coeff_le_mass _ _) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (shifted_coeff_le_mass _ _ _) (norm_nonneg _))

lemma integral_equation (x : K) :
    ∃ f : ℤ[X], f ≠ 0 ∧ f.natDegree ≤ Module.finrank ℚ K ∧
      f.eval₂ (Int.castRingHom K) x = 0 := by
  let f := IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ x)
  have hf : f ≠ 0 := mt IsFractionRing.integerNormalization_eq_zero_iff.mp
    (minpoly.ne_zero (Algebra.IsIntegral.isIntegral x))
  refine ⟨f, hf, ?_, IsLocalization.integerNormalization_aeval_eq_zero _ _ (minpoly.aeval ℚ x)⟩
  exact (le_natDegree_of_mem_supp _ (IsLocalization.integerNormalization_support
    (nonZeroDivisors ℤ) (minpoly ℚ x) (natDegree_mem_support_of_nonzero hf))).trans
    (minpoly.natDegree_le x)

omit [NumberField K] in
lemma eval_conjugate (p : ℤ[X]) (φ : K →+* ℂ) (x : K) :
    (p.map (Int.castRingHom ℂ)).eval (φ x) = φ (p.eval₂ (Int.castRingHom K) x) := by
  rw [eval_map, hom_eval₂, Subsingleton.elim (φ.comp (Int.castRingHom K)) (Int.castRingHom ℂ)]

private def rounded (J : ℂ[X]) : ℤ[X] :=
  ∑ i ∈ J.support, monomial i ⌊(J.coeff i).re⌋

private lemma rounded_degree (J : ℂ[X]) : (rounded J).natDegree ≤ J.natDegree := by
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  exact (natDegree_monomial_le _).trans (le_natDegree_of_mem_supp i hi)

private lemma rounded_coeff (J : ℂ[X]) (i : ℕ) :
    (rounded J).coeff i = ⌊(J.coeff i).re⌋ := by
  rw [rounded, finsetSum_coeff]
  simp_rw [coeff_monomial]
  rw [sum_ite_eq']
  split
  · rfl
  · next hi => simp [notMem_support_iff.mp hi]

/-- Only the real part of the error matters, since the divisor has real
coefficients. The convolution is bounded by the mass of the fixed divisor. -/
private lemma rounding_error (f : ℤ[X]) (J : ℂ[X]) (i : ℕ) :
    |((f.map (Int.castRingHom ℂ) * (J - (rounded J).map (Int.castRingHom ℂ))).coeff i).re| ≤
      mass (f.map (Int.castRingHom ℂ)) := by
  let G := f.map (Int.castRingHom ℂ)
  let E := J - (rounded J).map (Int.castRingHom ℂ)
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun j l => G.coeff j * E.coeff l), Complex.re_sum]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans (sum_le_mass G _))
  intro j _
  have hE : |(E.coeff (i - j)).re| ≤ 1 := by
    simp only [E, coeff_sub, coeff_map, Int.coe_castRingHom, Complex.sub_re, Complex.intCast_re,
      rounded_coeff]
    exact (abs_of_nonneg (Int.fract_nonneg _)).trans_le (Int.fract_lt_one _).le
  have hG : (G.coeff j).im = 0 := by simp [G]
  rw [Complex.mul_re, hG, zero_mul, sub_zero, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) hE).trans (Complex.abs_re_le_norm _)

/-- Polynomials agreeing at all conjugates differ by a multiple of the fixed
integral equation. Interpolation uniqueness kills the Euclidean remainder. -/
lemma round_lift {x : K} (hx : IntermediateField.adjoin ℚ ({x} : Set K) = ⊤)
    {f : ℤ[X]} (hf : f ≠ 0) (hfd : f.natDegree ≤ Module.finrank ℚ K)
    (hfx : f.eval₂ (Int.castRingHom K) x = 0) {k : ℕ} (hk : Module.finrank ℚ K ≤ k)
    {Q : ℤ[X]} (hQ : Q.natDegree ≤ k) {B : ℂ[X]} (hB : B.natDegree ≤ k)
    (he : ∀ φ : K →+* ℂ, B.eval (φ x) = φ (Q.eval₂ (Int.castRingHom K) x)) :
    ∃ P : ℤ[X], P.natDegree ≤ k ∧ P.eval₂ (Int.castRingHom K) x = Q.eval₂ (Int.castRingHom K) x ∧
      ∀ i, |(P.coeff i : ℝ)| ≤ ‖B.coeff i‖ + mass (f.map (Int.castRingHom ℂ)) := by
  let ι := Int.castRingHom ℂ
  let G := f.map ι
  let W := B - Q.map ι
  have hG : G ≠ 0 := mt (Polynomial.map_eq_zero_iff ι.injective_int).mp hf
  have hrem : W % G = 0 := by
    apply eq_zero_of_degree_lt_of_eval_index_eq_zero _ (primitive_inj hx)
    · refine (degree_mod_lt _ hG).trans_le ?_
      rw [card_univ, Embeddings.card]
      exact degree_map_le.trans (degree_le_natDegree.trans (by exact_mod_cast hfd))
    · intro φ _
      unfold W G ι
      rw [EuclideanDomain.mod_eq_sub_mul_div, eval_sub, eval_sub, eval_mul, eval_conjugate,
        eval_conjugate, hfx, he, map_zero, zero_mul, sub_self, sub_zero]
  let J := W / G
  have hJ : G * J = W := by
    simpa only [hrem, add_zero] using EuclideanDomain.div_add_mod W G
  have hdeg : f.natDegree + J.natDegree ≤ k := by
    by_cases hj : J = 0
    · simpa [hj] using hfd.trans hk
    rw [← natDegree_map_eq_of_injective ι.injective_int f, ← natDegree_mul hG hj, hJ]
    exact (natDegree_sub_le _ _).trans (max_le hB (natDegree_map_le.trans hQ))
  refine ⟨Q + f * rounded J, (natDegree_add_le _ _).trans (max_le hQ
    (natDegree_mul_le.trans ((Nat.add_le_add_left (rounded_degree J) _).trans hdeg))), ?_, ?_⟩
  · rw [eval₂_add, eval₂_mul, hfx, zero_mul, add_zero]
  intro i
  have hP : (Q + f * rounded J).map ι = B - G * (J - (rounded J).map ι) := by
    rw [Polynomial.map_add, Polynomial.map_mul, mul_sub, hJ]
    unfold W G
    abel
  have h := congrArg (fun p : ℂ[X] => (p.coeff i).re) hP
  simp only [coeff_map, ι, Int.coe_castRingHom, Complex.intCast_re, coeff_sub, Complex.sub_re] at h
  rw [h, sub_eq_add_neg]
  refine (abs_add_le _ _).trans (add_le_add (Complex.abs_re_le_norm _) ?_)
  rw [abs_neg]
  exact rounding_error f J i

private lemma eventual_budget (m : ℕ) {b : ℕ → ℝ}
    (hb : Tendsto (fun k : ℕ => (k : ℝ)^4 * b k) atTop (𝓝 0)) (M : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, (n : ℝ) ≤ (8 : ℝ)^k * b k + M →
      100 * m * (k+1) * k^3 * n ≤ 8^k := by
  have hp := tendsto_pow_const_mul_const_pow_of_lt_one 4
    (show 0 ≤ (8 : ℝ)⁻¹ by norm_num) (by norm_num)
  have he : Tendsto (fun k : ℕ => 200 * (m : ℝ) *
      ((k : ℝ)^4 * b k + (k : ℝ)^4 * ((8 : ℝ)⁻¹)^k * M)) atTop (𝓝 0) := by
    simpa only [zero_mul, add_zero, mul_zero] using
      (hb.add (hp.mul_const M)).const_mul (200 * (m : ℝ))
  filter_upwards [eventually_ge_atTop 1, he.eventually (gt_mem_nhds zero_lt_one)] with k hk h n hn
  have hk' : (k : ℝ) + 1 ≤ 2 * k := by linarith [show (1 : ℝ) ≤ k by exact_mod_cast hk]
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  calc
    _ ≤ 100 * (m : ℝ) * (2 * k) * (k : ℝ)^3 * n := by gcongr
    _ ≤ 100 * (m : ℝ) * (2 * k) * (k : ℝ)^3 * ((8 : ℝ)^k * b k + M) := by gcongr
    _ = 200 * (m : ℝ) * ((k : ℝ)^4 * b k + (k : ℝ)^4 * ((8 : ℝ)⁻¹)^k * M) * 8^k := by
      rw [inv_pow]
      field_simp
      ring
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right h.le (show 0 ≤ (8 : ℝ)^k by positivity)

end CoordinateCoding

open CoordinateCoding in
/-- A small coordinate in the cleared integral lattice admits integer grid
representatives at every sufficiently large level. -/
theorem coded_of_small {x : K} (hx : IntermediateField.adjoin ℚ ({x} : Set K) = ⊤)
    {D : ℕ} (hD : Clears x D) (m : ℕ) {y : ℕ → K} (hi : IntegralCoord D y)
    (hs : SmallCoord x y) : Coded x m y := by
  obtain ⟨b, hb, hB⟩ := small_interpolant hx hs
  obtain ⟨f, hf, hfd, hfx⟩ := integral_equation x
  filter_upwards [eventually_ge_atTop (Module.finrank ℚ K),
    eventual_budget m hb (mass (f.map (Int.castRingHom ℂ)))] with k hk hbudget
  obtain ⟨z, hz, a, ha⟩ := hi k
  obtain ⟨q, hq, heq⟩ := hD.2 z hz
  let Q := q + C a
  have hQ : Q.natDegree ≤ k := (natDegree_add_le _ _).trans
    (max_le (hq.le.trans hk) (by simp))
  have hQx : Q.eval₂ (Int.castRingHom K) x = (8 : K)^k * y k := by
    rw [eval₂_add, eval₂_C, heq, ha, Int.coe_castRingHom]
  obtain ⟨B, hBd, hBe, hBc⟩ := hB k hk
  have hscale := (natDegree_C_mul_le ((8 : ℂ)^k) B).trans hBd
  have he (φ : K →+* ℂ) : (C ((8 : ℂ)^k) * B).eval (φ x) = φ (Q.eval₂ (Int.castRingHom K) x) := by
    rw [eval_mul, eval_C, hBe, hQx, map_mul, map_pow, map_ofNat]
  obtain ⟨P, hd, heP, hP⟩ := round_lift hx hf hfd hfx hk hQ hscale he
  refine ⟨P, hd, heP.trans hQx, fun i => hbudget _ ?_⟩
  rw [Nat.cast_natAbs, Int.cast_abs]
  refine (hP i).trans (add_le_add_left ?_ _)
  rw [coeff_C_mul, norm_mul, norm_pow, Complex.norm_ofNat]
  exact mul_le_mul_of_nonneg_left (hBc i) (by positivity)

end TorsionFields
