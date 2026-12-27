import Research.CentralizerBinomial

/-! Characters of the normalized ordinary formal torus. The algebraic centralizer
condition is equivalent to the fixed-row binomial formula, and its integral
power approximants have an explicit coefficientwise precision bound. -/
namespace TorsionFields.Rigidity.Centralizer

open MvPowerSeries IsLocalRing

variable {ι R : Type*} [CommRing R] {p : ℕ} {f : MvPowerSeries ι R}

/-- Each multiplication by `p` gains one unit of combined degree and `p`-adic
precision. The estimate itself works over any ring, with no primeness condition. -/
lemma dvd_coeff_pow_sub_one (hf : constantCoeff f = 0) (p n k : ℕ) (d : ι →₀ ℕ)
    (hk : k + d.degree ≤ n + 1) :
    (p : R) ^ k ∣ coeff d ((1 + f) ^ (p ^ n) - 1) := by
  classical
  induction n generalizing k d with
  | zero =>
    by_cases hz : d.degree = 0
    · rw [(Finsupp.degree_eq_zero_iff d).mp hz, coeff_zero_eq_constantCoeff_apply]
      simp [hf]
    · rw [show k = 0 by omega, pow_zero]; exact one_dvd _
  | succ n ih =>
    rw [pow_succ, pow_mul, ← mul_geom_sum, coeff_mul]
    apply Finset.dvd_sum
    rintro ⟨x, y⟩ hxy
    rw [Finset.mem_antidiagonal] at hxy
    change x + y = d at hxy
    rw [← hxy, map_add] at hk
    by_cases hy : y.degree = 0
    · obtain _ | l := k
      · rw [pow_zero]; exact one_dvd _
      rw [pow_succ]
      apply mul_dvd_mul (ih l x (by omega))
      rw [(Finsupp.degree_eq_zero_iff y).mp hy, coeff_zero_eq_constantCoeff_apply]
      simp [map_sum, hf]
    · exact dvd_mul_of_dvd_left (ih k x (by omega)) _

variable [Fintype ι] [hprime : Fact p.Prime]

/-- Accuracy of *any* integral exponents lifting the tangent row modulo `p^n`.
In particular the monomials converge coefficientwise to the character. -/
theorem Commutes.approximation [IsAdicComplete (Ideal.span {(p : R)}) R] {σ : R →+* R}
    (hf : Commutes p σ f) (reg : IsLeftRegular (p : R))
    (hs : ∀ a, (p : R) ∣ σ a - a ^ p) (n : ℕ) (m : ι → ℕ)
    (hm : ∀ i, (p : R) ^ n ∣ linear f i - m i) (d : ι →₀ ℕ) (k : ℕ)
    (hk : k + d.degree ≤ n + 1) :
    (p : R) ^ k ∣ coeff d (1 + f) - coeff d (∏ i, (1 + X i) ^ m i) := by
  classical
  obtain ⟨g, hg, he⟩ := hf.factor reg hs n m hm
  rw [← map_sub, he, ← mul_sub_one, coeff_mul]
  apply Finset.dvd_sum
  rintro ⟨x, y⟩ hxy
  rw [Finset.mem_antidiagonal] at hxy
  change x + y = d at hxy
  rw [← hxy, map_add] at hk
  exact dvd_mul_of_dvd_right (dvd_coeff_pow_sub_one hg.constant p n k y (by omega)) _

/-- Classification with a prescribed row `b`. The coefficient identity is
integral; at `d = 0` it includes normalization at the origin. -/
theorem character_iff [IsLocalRing R] [IsDomain R] [CharZero R] [IsAdicComplete (maximalIdeal R) R]
    (hp : maximalIdeal R = Ideal.span {(p : R)}) (τ : R ≃+* R)
    (hτ : ∀ a, residue R (τ a) = residue R a ^ p) (b : ι → R) :
    (Commutes p τ.toRingHom f ∧ ∀ i, linear f i = b i) ↔
      (∀ i, τ (b i) = b i) ∧ ∀ d : ι →₀ ℕ,
        coeff d (1 + f) * (∏ i, ((d i).factorial : R)) =
          ∏ i, ∏ k ∈ Finset.range (d i), (b i - k) := by
  have reg : IsLeftRegular (p : R) := fun _ _ h =>
    mul_left_cancel₀ (Nat.cast_ne_zero.mpr hprime.out.ne_zero) h
  constructor
  · rintro ⟨hf, hl⟩
    rw [← funext hl]
    exact ⟨hf.fixed reg, hf.binomial hp τ hτ⟩
  rintro ⟨hb, hc⟩
  have : IsAdicComplete (Ideal.span {(p : R)}) R := hp ▸ inferInstanceAs
    (IsAdicComplete (maximalIdeal R) R)
  have hs (a : R) : (p : R) ∣ τ.toRingHom a - a ^ p := by
    rw [← Ideal.mem_span_singleton, ← hp, ← residue_eq_zero_iff, map_sub, map_pow]
    exact sub_eq_zero.mpr (hτ a)
  obtain ⟨g, hg, hl⟩ := (existsUnique_of_fixed reg hs b hb).exists
  have he : 1 + f = 1 + g := by
    ext d
    have hn : (∏ i, ((d i).factorial : R)) ≠ 0 := Finset.prod_ne_zero_iff.mpr
      fun _ _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    apply mul_right_cancel₀ hn
    rw [hc, hg.binomial hp τ hτ, funext hl]
  exact (add_left_cancel he).symm ▸ And.intro hg hl

end TorsionFields.Rigidity.Centralizer
