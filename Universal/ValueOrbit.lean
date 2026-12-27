import Universal.Spectrum

/-! Torsion kills the infinite tail before any automorphism is applied. -/

noncomputable section
namespace TorsionFields
open Finset Complex
open scoped Classical

variable {q : ℂ} {n : ℕ}

theorem W_unit (hq : ‖q‖ = 1) (k : ℕ) :
    W q k = (Hilbert12.TorsionSeparation.W q k : ℂ) := by
  rw [W, Hilbert12.TorsionSeparation.W, ofReal_prod]
  refine prod_congr rfl fun j _ => ?_
  have h : (q ^ j)⁻¹ = starRingEnd ℂ (q ^ j) := by
    apply inv_eq_of_mul_eq_one_right
    rw [mul_conj', norm_pow, hq, one_pow, ofReal_one, one_pow]
  rw [ofReal_pow, ← mul_conj', map_sub, map_one, h]

lemma W_vanish (hn : 0 < n) (hq : q ^ n = 1) {k : ℕ} (hk : n < k) : W q k = 0 := by
  unfold W
  exact prod_eq_zero (mem_Ico.mpr ⟨hn, hk⟩) (by rw [hq, sub_self, zero_mul])

theorem F_truncate (X : ℂ) (hn : 0 < n) (hq : q ^ n = 1) :
    F X q = 2 + q + ∑ k : Levels n, (d k.val : ℂ) * W q k.val * B k.val X 1 := by
  rw [F, germ, tsum_eq_sum (s := Icc 2 n)]
  · rw [← sum_coe_sort]
    exact congrArg (2 + q + ·) (sum_congr rfl fun k _ => ite_eq_left (mem_Icc.mp k.property).1)
  · intro k hk
    by_cases h : 2 ≤ k
    · have hnk : n < k := lt_of_not_ge fun h' => hk (mem_Icc.mpr ⟨h, h'⟩)
      rw [term, ite_eq_left h, W_vanish hn hq hnk, mul_zero, zero_mul]
    · exact ite_eq_right h

lemma map_W {A : Type} [FunLike A ℂ ℂ] [RingHomClass A ℂ ℂ] (σ : A) (q : ℂ) (k : ℕ) :
    σ (W q k) = W (σ q) k := by
  simp only [W, map_prod, map_mul, map_sub, map_one, map_pow, map_inv₀]

private lemma d_cast (k : ℕ) : (d k : ℂ) = 1 / ((2 * k ^ 2).factorial : ℂ) := by
  rw [d, Hilbert12.TorsionSeparation.factorialCoeff, ofReal_div, ofReal_one, ofReal_natCast]

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
  (x : K) (hx : ‖algebraMap K ℂ x‖ < 1)

omit [NumberField K]

include hx in
theorem F_orbit (hn : 0 < n) (hq : q ^ n = 1) (σ : Gal(ℂ/K)) :
    σ (F (algebraMap K ℂ x) q) = 2 + σ q + ∑ k : Levels n,
      (d k.val : ℂ) * W (σ q) k.val *
        (∑ a : Word k.val, weight (algebraMap K ℂ x) a *
          mode (algebraMap K ℂ x) a σ.toRingEquiv) := by
  rw [F_truncate _ hn hq]
  simp only [map_add, map_ofNat, map_sum, map_mul, d_cast, map_div₀, map_one, map_natCast,
    map_W, B_orbit x hx]

include hx in
theorem isAlgebraic_F (hq : q ∈ torsion) : IsAlgebraic K (F (algebraMap K ℂ x) q) := by
  obtain ⟨n, hn, h⟩ := hq
  have hq : IsIntegral K q := by
    apply IsIntegral.of_pow hn
    rw [h]
    exact isIntegral_one
  have h2 : IsIntegral K (2 : ℂ) := by simpa using (isIntegral_natCast (R := K) (B := ℂ) 2)
  rw [F_truncate _ hn h]
  apply IsIntegral.isAlgebraic
  refine (h2.add hq).add (IsIntegral.sum _ fun k _ =>
    (IsIntegral.mul ?_ ?_).mul (isAlgebraic_B x hx k.val).isIntegral)
  · rw [d_cast, one_div]
    exact (isIntegral_natCast _).inv
  · exact IsIntegral.prod _ fun j _ =>
      (isIntegral_one.sub (hq.pow j)).mul (isIntegral_one.sub (hq.pow j).inv)

include hx in
theorem commute_F (hq : q ∈ torsion) (σ τ : Gal(ℂ/K)) :
    σ (τ (F (algebraMap K ℂ x) q)) = τ (σ (F (algebraMap K ℂ x) q)) := by
  obtain ⟨n, hn, h⟩ := hq
  let : NeZero n := ⟨hn.ne'⟩
  have hq : (σ * τ) q = (τ * σ) q := by
    change σ.toRingEquiv (τ.toRingEquiv q) = τ.toRingEquiv (σ.toRingEquiv q)
    rw [cyc_spec τ.toRingEquiv h, map_pow, cyc_spec σ.toRingEquiv h, map_pow,
      cyc_spec τ.toRingEquiv h, pow_right_comm]
  have hm {k : ℕ} (a : Word k) : mode (algebraMap K ℂ x) a (σ * τ).toRingEquiv =
      mode (algebraMap K ℂ x) a (τ * σ).toRingEquiv := by
    change modeHom x hx a (σ * τ) = modeHom x hx a (τ * σ)
    rw [map_mul, map_mul, mul_comm]
  rw [← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply τ σ, F_orbit x hx hn h, F_orbit x hx hn h]
  simp only [hq, hm]

variable (n) [NeZero n]

lemma principal_pow_torsion (a : ℕ) : principal n ^ a ∈ torsion :=
  ⟨n, NeZero.pos n, by rw [pow_right_comm, (principal_primitive n).pow_eq_one, one_pow]⟩

include hx in
theorem isAlgebraic_primitiveMean : IsAlgebraic K (primitiveMean (algebraMap K ℂ x) n) := by
  rw [primitiveMean, div_eq_mul_inv]
  exact ((IsIntegral.sum _ fun u _ =>
    (isAlgebraic_F x hx (principal_pow_torsion n u.val.val)).isIntegral).mul
      (isIntegral_natCast _).inv).isAlgebraic

include hx in
theorem commute_primitiveMean (σ τ : Gal(ℂ/K)) :
    σ (τ (primitiveMean (algebraMap K ℂ x) n)) = τ (σ (primitiveMean (algebraMap K ℂ x) n)) := by
  simp only [primitiveMean, map_div₀, map_sum, map_natCast]
  exact congrArg (· / (Fintype.card (ZMod n)ˣ : ℂ))
    (sum_congr rfl fun u _ => commute_F x hx (principal_pow_torsion n u.val.val) σ τ)

variable {x n} {L : IntermediateField K ℂ} [FiniteDimensional K L] [IsAbelianGalois K L]
  {R : Type} [CommGroup R] (M : Model x L n R)

omit [FiniteDimensional K L]

theorem Model.map_F (hx : ‖algebraMap K ℂ x‖ < 1) (σ : Gal(ℂ/K)) (u : (ZMod n)ˣ) :
    σ (F (algebraMap K ℂ x) (principal n ^ u.val.val)) = M.eval u (M.read σ) := by
  have hq : (principal n ^ u.val.val) ^ n = 1 := by
    rw [pow_right_comm, (principal_primitive n).pow_eq_one, one_pow]
  have he : σ (principal n ^ u.val.val) = principal n ^ (cyc n σ.toRingEquiv * u).val.val :=
    cyc_pow σ.toRingEquiv (principal_primitive n).pow_eq_one u.val
  rw [F_orbit x hx (NeZero.pos n) hq, he]
  simp only [Model.eval, M.power_read, M.mode_read]

theorem Model.map_primitiveMean (hx : ‖algebraMap K ℂ x‖ < 1) (σ : Gal(ℂ/K)) :
    σ (primitiveMean (algebraMap K ℂ x) n) = M.avg (M.read σ) := by
  simp only [primitiveMean, map_div₀, map_sum, map_natCast, M.map_F hx, Model.avg]

end TorsionFields
