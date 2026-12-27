import Universal.ExactLevelsOrbit
import Universal.MixedSpectrum
import Universal.LargeSpectrumBounds

noncomputable section
namespace TorsionFields
open Finset Complex
open scoped Classical
open Hilbert12.TorsionSeparation (argument_separation factorialCoeff_decay root_gap)

/-- The fourth-power totient estimate pays for the mixed Gauss bound at all
frequencies below `R`, with a factor `R` left for summing the errors. -/
private lemma gauss_half {D n R : ℕ} [NeZero n] (hn : (6 * D) ^ 4 * R ^ 6 ≤ n) :
    (D : ℝ) * Real.sqrt n / n.totient * Real.sqrt R * R ≤ 1 / 2 := by
  have hp : 0 < (n.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos n)
  have hφ : (n : ℝ) ^ 3 ≤ (3 * (n.totient : ℝ)) ^ 4 := by
    exact_mod_cast totient_fourth_bound n
  have h : (6 * (D : ℝ)) ^ 4 * R ^ 6 ≤ n := by exact_mod_cast hn
  have hs (a : ℕ) : Real.sqrt a ^ 4 = (a : ℝ) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ hp (by norm_num), one_mul]
  apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by positivity)
  apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 3 ^ 4)
  calc
    _ = (6 * (D : ℝ)) ^ 4 * R ^ 6 * (n : ℝ) ^ 2 := by simp only [mul_pow, hs]; ring
    _ ≤ (n : ℝ) * n ^ 2 := mul_le_mul_of_nonneg_right h (sq_nonneg _)
    _ = (n : ℝ) ^ 3 := by ring
    _ ≤ (3 * (n.totient : ℝ)) ^ 4 := hφ
    _ = _ := mul_pow _ _ _

private lemma geom_expansion {z : ℂ} (hz : ‖z‖ = 1) (R : ℕ) :
    ‖∑ i ∈ range R, z ^ i‖ ^ 2 =
      (∑ i ∈ range R, ∑ j ∈ range R, z ^ ((i : ℤ) - j)).re := by
  have hz' : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
  have he : (∑ i ∈ range R, ∑ j ∈ range R, z ^ ((i : ℤ) - j)) =
      (↑‖∑ i ∈ range R, z ^ i‖ : ℂ) ^ 2 := by
    rw [← Complex.mul_conj', map_sum, sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [zpow_sub₀ hz', zpow_natCast, zpow_natCast, div_eq_mul_inv,
      inv_eq_conj (by rw [norm_pow, hz, one_pow])]
  rw [he, ← ofReal_pow, ofReal_re]

/-- The mean square of the geometric sum is at least half the diagonal.
Only off-diagonal entries require a Gauss estimate. -/
private lemma geom_mean {D n R : ℕ} [NeZero n] {G : Type} [Group G] [Fintype G]
    (c : G →* (ZMod n)ˣ) (hc : c.range.index ≤ D) (u : (ZMod n)ˣ)
    (hn : (6 * D) ^ 4 * R ^ 6 ≤ n) :
    (R : ℝ) / 2 ≤ (∑ g, ‖∑ i ∈ range R, (principal n ^ (c g * u).val.val) ^ i‖ ^ 2) /
      (Fintype.card G : ℝ) := by
  let Q (g : G) := principal n ^ (c g * u).val.val
  let E := (D : ℝ) * Real.sqrt n / n.totient * Real.sqrt R
  let M (i j : ℕ) := (∑ g, Q g ^ ((i : ℤ) - j)) / (Fintype.card G : ℂ)
  have hQ (g : G) : ‖Q g‖ = 1 := by
    unfold Q
    rw [norm_pow, (principal_primitive n).norm'_eq_one (NeZero.ne _), one_pow]
  have hE : 0 ≤ E := by unfold E; positivity
  have hM (i) (hi : i ∈ range R) (j) (hj : j ∈ range R) :
      (if i = j then (1 : ℝ) else 0) - E ≤ (M i j).re := by
    by_cases he : i = j
    · subst j
      simp [M, Fintype.card_ne_zero, hE]
    rw [ite_eq_right he, zero_sub]
    have hne : (i : ℤ) - j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast he)
    have hab : ((i : ℤ) - j).natAbs ≤ R := by
      have := mem_range.mp hi
      have := mem_range.mp hj
      omega
    have hb : ‖M i j‖ ≤ E := by
      have hm := mixed_gauss c hc u 1 _ hne
      simp only [MonoidHom.one_apply, one_mul] at hm
      refine hm.trans ?_
      unfold E
      gcongr
    exact (abs_le.mp ((abs_re_le_norm _).trans hb)).1
  have ha (i) (hi : i ∈ range R) : 1 - (R : ℝ) * E ≤ ∑ j ∈ range R, (M i j).re := by
    simpa only [sum_sub_distrib, sum_ite_eq, ite_eq_left hi, sum_const, card_range,
      nsmul_eq_mul] using sum_le_sum (hM i hi)
  calc
    _ ≤ (R : ℝ) * (1 - R * E) := by
      have he : E * R ≤ 1 / 2 := gauss_half hn
      linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg R)]
    _ = ∑ _i ∈ range R, (1 - (R : ℝ) * E) := by rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ ∑ i ∈ range R, ∑ j ∈ range R, (M i j).re := sum_le_sum ha
    _ = (∑ g, ‖∑ i ∈ range R, Q g ^ i‖ ^ 2) / (Fintype.card G : ℝ) := by
      simp_rw [geom_expansion (hQ _) R]
      simp only [M, ← Complex.re_sum, ← sum_div, ← ofReal_natCast, div_ofReal_re]
      simp_rw [sum_comm (s := univ) (t := range R)]

/-- A nonzero chord to an `r`-th root on the other side of a collision
forces the geometric sum to be strictly smaller than its mean bound. -/
private lemma geom_small {r R : ℕ} (hr : r < R) {z : ℂ} (hz : ‖z‖ = 1)
    (h : 1 ≤ (r : ℝ) * (3 / 26 * ‖1 - z‖ ^ 2)) :
    ‖∑ i ∈ range R, z ^ i‖ ^ 2 < (R : ℝ) / 2 := by
  have hb := norm_sub_le (z ^ R) (1 : ℂ)
  rw [norm_one, norm_pow, hz, one_pow, ← geom_sum_mul z R, norm_mul, norm_sub_rev z 1] at hb
  have hs := (sq_le_sq₀ (by positivity) (by positivity)).mpr hb
  rw [mul_pow] at hs
  calc
    _ ≤ ‖∑ i ∈ range R, z ^ i‖ ^ 2 * (r * (3 / 26 * ‖1 - z‖ ^ 2)) :=
      le_mul_of_one_le_right (sq_nonneg _) h
    _ = r * (3 / 26 * (‖∑ i ∈ range R, z ^ i‖ ^ 2 * ‖1 - z‖ ^ 2)) := by ring
    _ ≤ (r : ℝ) * (3 / 26 * (1 + 1) ^ 2) := by gcongr
    _ < _ := by linarith [show (r : ℝ) < R by exact_mod_cast hr, Nat.cast_nonneg (α := ℝ) r]

variable (K : Type) [Field K] [NumberField K] [Algebra K ℂ]

/-- The cyclotomic image need not be the full group of units. -/
private lemma finite_orbit {n : ℕ} [NeZero n] {q : ℂ} (hq : IsPrimitiveRoot q n) :
    ∃ (G : Type) (_ : CommGroup G) (_ : Fintype G) (c : G →* (ZMod n)ˣ) (u : (ZMod n)ˣ),
      c.range.index ≤ Module.finrank ℚ K ∧
      ∀ g, ∃ τ : Gal(ℂ/K), principal n ^ (c g * u).val.val = τ q := by
  obtain ⟨i, hi, hcop, he⟩ := (principal_primitive n).isPrimitiveRoot_iff.mp hq
  let u := ZMod.unitOfCoprime i hcop
  have hu : principal n ^ u.val.val = q := by
    rw [show u.val = (i : ZMod n) from ZMod.coe_unitOfCoprime _ _, ZMod.val_natCast,
      Nat.mod_eq_of_lt hi, he]
  obtain ⟨G, _, _, ⟨M⟩⟩ := exists_model (0 : K) (by simp) ⊥ n
  refine ⟨G, inferInstance, inferInstance, M.power, u, M.power_index_le, ?_⟩
  intro g
  obtain ⟨τ, rfl⟩ := M.onto g
  refine ⟨τ, ?_⟩
  rw [← hu, M.power_read]
  exact (cyc_pow τ.toRingEquiv (principal_primitive n).pow_eq_one u.val).symm

private lemma small_order {r : ℕ} [NeZero r] {θ : ℂ} (hθ : IsPrimitiveRoot θ r)
    (hclose : ∀ τ : Gal(ℂ/K), ‖1 - τ θ‖ ≤ 6 / 13) :
    r < (6 * Module.finrank ℚ K) ^ 4 := by
  by_contra! hlarge
  obtain ⟨G, _, _, c, u, hc, horb⟩ := finite_orbit K hθ
  let Q (g : G) := principal r ^ (c g * u).val.val
  have hlow (g : G) : 1 / 2 < (Q g).re := by
    obtain ⟨τ, hτ⟩ := horb g
    have h := (abs_le.mp ((abs_re_le_norm _).trans (hclose τ))).2
    rw [sub_re, one_re, ← hτ] at h
    unfold Q
    linarith
  have hmean : 1 / 2 < ((∑ g, Q g) / (Fintype.card G : ℂ)).re := by
    rw [← ofReal_natCast, div_ofReal_re, re_sum, lt_div_iff₀ (by positivity)]
    simpa [mul_comm] using sum_lt_sum_of_nonempty univ_nonempty (fun g _ => hlow g)
  have hu : ‖(∑ g, Q g) / (Fintype.card G : ℂ)‖ ≤
      (Module.finrank ℚ K : ℝ) * Real.sqrt r / r.totient := by
    simpa only [Q, MonoidHom.one_apply, one_mul] using mixed_gauss_linear c hc u 1
  have hb : (Module.finrank ℚ K : ℝ) * Real.sqrt r / r.totient ≤ 1 / 2 := by
    simpa using gauss_half (D := Module.finrank ℚ K) (n := r) (R := 1) (by simpa using hlarge)
  exact (not_lt_of_ge ((abs_le.mp ((abs_re_le_norm _).trans (hu.trans hb))).2)) hmean

variable {K} (x : K) (hx : ‖algebraMap K ℂ x‖ < 1)

omit [NumberField K] in
include hx in
private lemma orbit_chord {n : ℕ} [NeZero n] {q : ℂ} (hq : q ^ n = 1) (σ : Gal(ℂ/K))
    (hσ : σ (F (algebraMap K ℂ x) q) = F (algebraMap K ℂ x) q) (τ : Gal(ℂ/K)) :
    ‖1 - τ (σ q / q)‖ ≤ 3 / 26 * ‖1 - τ q‖ ^ 2 := by
  have hu (g : Gal(ℂ/K)) : ‖g q‖ = 1 := Complex.norm_eq_one_of_pow_eq_one
    (show (g q) ^ n = 1 by rw [← map_pow, hq, map_one]) (NeZero.ne _)
  have he := map_F_separation x hx hq (τ * σ)
  rw [AlgEquiv.mul_apply, hσ] at he
  have ht : τ q ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  rw [map_div₀, one_sub_div ht, norm_div, hu τ, div_one]
  exact argument_separation factorialCoeff_decay (hu τ) (hu (τ * σ)) (bounded_map_B x hx n τ)
    (bounded_map_B x hx n (τ * σ)) ((map_F_separation x hx hq τ).symm.trans he)

include hx in
/-- At every order above the uniform threshold, fixing the value at any
primitive argument forces the argument itself to be fixed. -/
theorem fix_argument_of_fix_F {n : ℕ} (hn : (6 * Module.finrank ℚ K) ^ 28 ≤ n)
    {q : ℂ} (hq : IsPrimitiveRoot q n) (σ : Gal(ℂ/K))
    (hσ : σ (F (algebraMap K ℂ x) q) = F (algebraMap K ℂ x) q) : σ q = q := by
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hn' : 0 < n := lt_of_lt_of_le (by positivity) hn
  let : NeZero n := ⟨hn'.ne'⟩
  by_contra hne
  let θ := σ q / q
  have hθ : θ ^ n = 1 := by
    unfold θ
    rw [div_pow, ← map_pow, hq.pow_eq_one, map_one, div_one]
  obtain ⟨r, hr, hp⟩ := IsPrimitiveRoot.exists_pos hθ hn'.ne'
  let : NeZero r := ⟨hr.ne'⟩
  let R := (6 * Module.finrank ℚ K) ^ 4
  have hsep (τ : Gal(ℂ/K)) : ‖1 - τ θ‖ ≤ 3 / 26 * ‖1 - τ q‖ ^ 2 :=
    orbit_chord x hx hq.pow_eq_one σ hσ τ
  have hu (τ : Gal(ℂ/K)) : ‖τ q‖ = 1 := Complex.norm_eq_one_of_pow_eq_one
    (show (τ q) ^ n = 1 by rw [← map_pow, hq.pow_eq_one, map_one]) hn'.ne'
  have hs : r < R := by
    apply small_order K hp
    intro τ
    have hb : ‖1 - τ q‖ ≤ 2 := by
      simpa [hu, one_add_one_eq_two] using norm_sub_le (1 : ℂ) (τ q)
    exact (hsep τ).trans ((mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (norm_nonneg _) (by norm_num)).mpr hb) (by norm_num)).trans (by norm_num))
  obtain ⟨G, _, _, c, u, hc, horb⟩ := finite_orbit K hq
  have hm := geom_mean c hc u (R := R) (by unfold R; rw [← pow_mul, ← pow_add]; exact hn)
  have hb (g : G) : ‖∑ i ∈ range R, (principal n ^ (c g * u).val.val) ^ i‖ ^ 2 < (R : ℝ) / 2 := by
    obtain ⟨τ, hτ⟩ := horb g
    rw [hτ]
    apply geom_small hs (hu τ)
    have ht : 1 ≠ τ θ := by
      intro he
      exact div_ne_one_of_ne hne (τ.injective (he.symm.trans (map_one τ).symm))
    have he : (τ θ) ^ r = 1 := by rw [← map_pow, hp.pow_eq_one, map_one]
    exact (root_gap hr (one_pow r) he ht).trans
      (mul_le_mul_of_nonneg_left (hsep τ) (Nat.cast_nonneg _))
  apply not_lt_of_ge hm
  rw [div_lt_iff₀ (by positivity)]
  simpa [mul_comm] using sum_lt_sum_of_nonempty univ_nonempty (fun g _ => hb g)

end TorsionFields
