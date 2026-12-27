import Universal.FiveArithmetic

noncomputable section
namespace TorsionFields.Five
open IntermediateField NumberField IsDedekindDomain Polynomial
open scoped Classical

-- The second integer has trace 2p, which detects inertia even in residue
-- characteristic three. Its monic equation uses 700002 = 9 · 77778.
private lemma cubic_integers {F : Type*} [Field F] [CharZero F] (t : F) (n : ℕ)
    (ht : t ^ 3 - 3 * n * t - 2 * 700002 * n = 0) :
    IsIntegral ℤ t ∧ IsIntegral ℤ (t ^ 2 / 3) := by
  constructor
  · refine ⟨X ^ 3 - C (3 * (n : ℤ)) * X - C (2 * 700002 * (n : ℤ)), by monicity!, ?_⟩
    rw [← aeval_def]
    simp only [map_sub, map_pow, map_mul, aeval_X, map_ofNat, map_natCast]
    exact ht
  · refine ⟨X * (X - C (n : ℤ)) ^ 2 - C (3 * 155556 ^ 2 * (n : ℤ) ^ 2), by monicity!, ?_⟩
    rw [← aeval_def]
    simp only [map_sub, map_pow, map_mul, aeval_X, map_ofNat, map_natCast]
    have he : t * (t ^ 2 / 3 - n) = 3 * 155556 * n := by
      linear_combination ht / 3
    rw [div_mul_eq_mul_div, ← mul_pow, he]
    ring

-- If the three conjugates have the same reduction, the sum of the roots
-- and a divided difference give 3n = 0. The trace of t²/3 then gives n = 0.
private lemma inertia_reduction {R S : Type*} [CommRing R] [IsDomain R] [CharZero R]
    [CommRing S] [IsDomain S] (n : ℕ) (t b : R) (f : R →+* R) (π : R →+* S)
    (ht : t ^ 3 - 3 * n * t - 2 * 700002 * n = 0) (hb : 3 * b = t ^ 2)
    (h₁ : f t ≠ t) (h₂ : f (f t) ≠ t) (hfix : ∀ a, π (f a) = π a) : (n : S) = 0 := by
  have pair : t ^ 2 + t * f t + f t ^ 2 = 3 * n := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr h₁)
    have h := congrArg f ht
    simp only [map_sub, map_mul, map_pow, map_ofNat, map_natCast, map_zero] at h
    linear_combination h - ht
  have sum : t + f t + f (f t) = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr h₂)
    have h := congrArg f pair
    simp only [map_add, map_mul, map_pow, map_ofNat, map_natCast] at h
    linear_combination h - pair
  have trace : b + f b + f (f b) = 2 * n := by
    have hb' := congrArg f hb
    have hb'' := congrArg f hb'
    simp only [map_mul, map_ofNat, map_pow] at hb' hb''
    apply mul_left_cancel₀ (show (3 : R) ≠ 0 by norm_num)
    linear_combination hb + hb' + hb'' + 2 * pair + (f (f t) - t - f t) * sum
  have hp := congrArg π pair
  have hs := congrArg π sum
  have ht' := congrArg π trace
  simp only [map_add, map_mul, map_pow, map_ofNat, map_natCast, map_zero, hfix] at hp hs ht'
  apply sq_eq_zero_iff.mp
  linear_combination ((n : S) - π b) * (π t * hs - hp) + (n : S) * ht'

/-- The order-five cubic is unramified away from the primes above p. -/
theorem unramified_L (v : HeightOneSpectrum (𝓞 K)) (hp : (p : 𝓞 K) ∉ v.asIdeal) :
    Ground.Unramified L v.asIdeal := by
  have : NumberField L := NumberField.of_module_finite K L
  have : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  intro Q hQ hQv
  have : Q.LiesOver v.asIdeal := ⟨hQv.symm⟩
  have : Q.IsMaximal := (⟨Q, hQ, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩ :
    HeightOneSpectrum (𝓞 L)).isMaximal
  rw [← Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal Q Gal(L/K),
    ← Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(L/K)) v.asIdeal Q,
    ← Subgroup.eq_bot_iff_card, Subgroup.eq_bot_iff_forall]
  intro σ hσ
  by_contra hn
  let t : L := ⟨w, w_mem_L⟩
  have moved (g : Gal(L/K)) (hg : g ≠ 1) : g t ≠ t := by
    intro h
    have he : g.toAlgHom = (1 : Gal(L/K)).toAlgHom :=
      adjoin_algHom_ext K (by rintro _ rfl; exact h)
    exact hg (AlgEquiv.ext fun a => DFunLike.congr_fun he a)
  have h₂ : σ ^ 2 ≠ 1 := by
    intro he
    have h₃ : σ ^ 3 = 1 := by
      rw [← finrank_L, ← IsGalois.card_aut_eq_finrank]
      exact pow_card_eq_one'
    rw [pow_succ, he, one_mul] at h₃
    exact hn h₃
  have ht : t ^ 3 - 3 * p * t - 2 * 700002 * p = 0 := by
    apply L.val.injective
    simp only [map_sub, map_pow, map_mul, map_ofNat, map_natCast, map_zero]
    have h := aeval_w
    simp only [cubic, map_sub, map_pow, map_mul, aeval_X, map_ofNat, map_natCast] at h
    exact h
  obtain ⟨hi, hj⟩ := cubic_integers t p ht
  let a : 𝓞 L := ⟨t, hi⟩
  let b : 𝓞 L := ⟨t ^ 2 / 3, hj⟩
  let f := RingOfIntegers.mapRingHom σ.toRingHom
  apply hp
  rw [← hQv, Ideal.mem_comap, map_natCast, ← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
  refine inertia_reduction p a b f (Ideal.Quotient.mk Q) ?_ ?_ ?_ ?_ ?_
  · apply RingOfIntegers.ext
    simp only [map_sub, map_pow, map_mul, map_ofNat, map_natCast, map_zero]
    exact ht
  · apply RingOfIntegers.ext
    simp only [map_mul, map_ofNat, map_pow]
    exact mul_div_cancel₀ (t ^ 2) (by norm_num : (3 : L) ≠ 0)
  · exact fun h => moved σ hn (congrArg (algebraMap (𝓞 L) L) h)
  · rw [sq] at h₂
    exact fun h => moved (σ * σ) h₂ (congrArg (algebraMap (𝓞 L) L) h)
  · exact fun z => Ideal.Quotient.eq.mpr (Ideal.mem_inertia.mp hσ z)

end TorsionFields.Five
