import Universal.FiveArithmetic
import Mathlib.RingTheory.RamificationInertia.Basic

noncomputable section
namespace TorsionFields.Five
open NumberField IsDedekindDomain Polynomial

private lemma index_le_finrank {R S : Type*} [CommRing R] [IsDomain R] [CommRing S]
    [Algebra R S] [Module.Finite R S] [Module.Flat R S] (Q : Ideal S) [Q.IsPrime] :
    Q.ramificationIdx R ≤ Module.finrank R S := by
  let := (Algebra.QuasiFinite.finite_primesOver (S := S) (Q.under R)).fintype
  rw [← Ideal.sum_ramification_inertia_eq_finrank (Q.under R) S]
  refine (Nat.le_mul_of_pos_right _ (Q.inertiaDeg_pos R)).trans ?_
  exact Finset.single_le_sum (f := fun q : (Q.under R).primesOver S =>
    q.1.ramificationIdx R * q.1.inertiaDeg R) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ (Ideal.primesOver.mk (Q.under R) Q))

private lemma exists_integral_root : ∃ W : 𝓞 L, W ^ 3 = (p : 𝓞 L) * (3 * W + 1400004) := by
  let y : L := ⟨w, w_mem_L⟩
  have hy : y ^ 3 = (p : L) * (3 * y + 1400004) := by
    apply L.val.injective
    have h := aeval_w
    simp only [cubic, map_sub, map_pow, aeval_X, map_mul, map_natCast, map_ofNat] at h
    rw [map_pow, map_mul, map_natCast, map_add, map_mul, map_ofNat, map_ofNat,
      show L.val.toRingHom y = w from rfl]
    linear_combination h
  have hi : IsIntegral ℤ y := by
    refine ⟨(X : ℤ[X]) ^ 3 - C (3 * (p : ℤ)) * X - C (1400004 * (p : ℤ)), by monicity!, ?_⟩
    rw [← aeval_def]
    simp only [map_sub, map_pow, aeval_X, map_mul, map_natCast, map_ofNat]
    linear_combination hy
  let W : 𝓞 L := ⟨y, hi⟩
  refine ⟨W, ?_⟩
  apply RingOfIntegers.ext
  change algebraMap (𝓞 L) L (W ^ 3) = algebraMap (𝓞 L) L ((p : 𝓞 L) * (3 * W + 1400004))
  rw [map_pow, map_mul, map_natCast, map_add, map_mul, map_ofNat, map_ofNat]
  exact hy

-- At a prime containing p, W vanishes and the second factor is prime to Q.
private lemma three_dvd_absolute_index {S : Type*} [CommRing S] [IsDedekindDomain S]
    [CharZero S] (Q : Ideal S) [hQ : Q.IsPrime] (hp : (p : S) ∈ Q) (W : S)
    (hW : W ^ 3 = (p : S) * (3 * W + 1400004)) : 3 ∣ Q.ramificationIdx ℤ := by
  let P : Ideal ℤ := Ideal.span {(p : ℤ)}
  have : Q.LiesOver P := (Ideal.liesOver_span_iff hQ.ne_top
    (Nat.prime_iff_prime_int.mp p_prime)).mpr (by rwa [map_natCast])
  have hmap : P.map (algebraMap ℤ S) = Ideal.span {(p : S)} := by
    unfold P
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  have hne : P.map (algebraMap ℤ S) ≠ ⊥ := by
    rw [hmap, Ne, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr p_pos.ne'
  have hP : P ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr p_pos.ne')
  have hprime := Ideal.prime_of_isPrime (Ideal.ne_bot_of_liesOver_of_ne_bot hP Q) hQ
  have hw : W ∈ Q := hQ.mem_of_pow_mem 3 (by rw [hW]; exact Q.mul_mem_right _ hp)
  have hu : ¬ Q ∣ Ideal.span {3 * W + 1400004} := by
    rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
    intro h
    have hn : (1400004 : ℤ) ∉ P := by
      unfold P
      rw [Ideal.mem_span_singleton]
      decide
    rw [Q.over_def P, Ideal.mem_under, map_ofNat] at hn
    exact hn (by simpa only [add_sub_cancel_left] using Q.sub_mem h (Q.mul_mem_left 3 hw))
  have he := congrArg (fun x : S => emultiplicity Q (Ideal.span {x})) hW
  simp only [← Ideal.span_singleton_pow, ← Ideal.span_singleton_mul_span_singleton,
    emultiplicity_pow hprime, emultiplicity_mul hprime, emultiplicity_eq_zero.mpr hu, add_zero] at he
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity P Q hne, hmap, multiplicity,
    ← he, ENat.toNat_mul, ENat.toNat_natCast]
  exact dvd_mul_right _ _

/-- Every prime of K over p is totally ramified in the cyclic cubic extension. -/
theorem ramificationIdx_of_mem_p (v : HeightOneSpectrum (𝓞 K)) (hp : (p : 𝓞 K) ∈ v.asIdeal)
    (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver v.asIdeal] : Q.ramificationIdx (𝓞 K) = 3 := by
  have : NumberField L := NumberField.of_module_finite K L
  have hpQ : (p : 𝓞 L) ∈ Q := by
    rw [Q.over_def v.asIdeal, Ideal.mem_under, map_natCast] at hp
    exact hp
  obtain ⟨W, hW⟩ := exists_integral_root
  have hd := three_dvd_absolute_index Q hpQ W hW
  rw [Ideal.ramificationIdx_tower (R := ℤ) v.asIdeal Q] at hd
  have hv := index_le_finrank (R := ℤ) v.asIdeal
  rw [← IsFractionRing.finrank_eq ℤ ℚ (𝓞 K) K, finrank_K] at hv
  have hQ := index_le_finrank (R := 𝓞 K) Q
  rw [← IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L, finrank_L] at hQ
  have hpos := v.asIdeal.ramificationIdx_pos ℤ
  have hdQ := (Nat.prime_three.dvd_mul.mp hd).resolve_left (by omega)
  exact le_antisymm hQ (Nat.le_of_dvd (Q.ramificationIdx_pos (𝓞 K)) hdQ)

theorem not_unramified_of_mem_p (v : HeightOneSpectrum (𝓞 K)) (hp : (p : 𝓞 K) ∈ v.asIdeal) :
    ¬ Ground.Unramified L v.asIdeal := by
  have : NumberField L := NumberField.of_module_finite K L
  obtain ⟨Q, hQ, hQv⟩ : Nonempty (v.asIdeal.primesOver (𝓞 L)) := inferInstance
  intro h
  have he := h Q hQ (Q.over_def v.asIdeal).symm
  rw [ramificationIdx_of_mem_p v hp Q] at he
  exact absurd he (by decide)

end TorsionFields.Five
