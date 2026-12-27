import Universal.Prime.Masses
import OAI.NumberTheory.Transcendence.Arith.Place.Defs

noncomputable section
namespace TorsionFields.PrimeEstimate
open NumberField Finset Module
open OAI.NumberTheory.Transcendence.Arith (FinPlace)
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {B : ℝ}

/-- The residue degrees of any set of places over one prime sum to at most the degree. -/
private lemma sum_f_le (s : Finset (Place K)) {p : ℕ} (hp : p.Prime)
    (hs : ∀ v ∈ s, (FinPlace.resPrime v).val = p) :
    ∑ v ∈ s, FinPlace.f v ≤ finrank ℚ K := by
  let P := Ideal.span {(p : ℤ)}
  have : P.IsPrime := Ideal.isPrime_span_singleton_of_prime (Nat.prime_iff_prime_int.mp hp)
  let := (Algebra.QuasiFinite.finite_primesOver (S := 𝓞 K) P).fintype
  let e : ↥s → P.primesOver (𝓞 K) := fun v =>
    ⟨v.val.asIdeal, v.val.isPrime, ⟨by rw [FinPlace.under_int, hs _ v.property]⟩⟩
  rw [← RingOfIntegers.rank K, ← Ideal.sum_ramification_inertia_eq_finrank P (𝓞 K),
    ← sum_attach s]
  refine sum_le_sum_of_injOn e ?_ (subset_univ _) ?_ (fun _ _ _ => Nat.zero_le _)
  · intro v _ w _ h
    exact Subtype.ext (IsDedekindDomain.HeightOneSpectrum.asIdeal_injective
      (congrArg Subtype.val h))
  · exact fun v _ => Nat.le_mul_of_pos_left _ (FinPlace.e_pos v.val)

private lemma two_le_f {v : Place K} (hv : ¬ v.asIdeal.absNorm.Prime) : 2 ≤ FinPlace.f v := by
  have := FinPlace.f_pos v
  by_contra! h
  apply hv
  rw [FinPlace.absNorm_eq, show FinPlace.f v = 1 by omega, pow_one]
  exact (FinPlace.resPrime v).property

lemma high_eq_zero_of_finrank_eq_one (hd : finrank ℚ K = 1) (B : ℝ) : high K B = 0 := by
  unfold high selected
  refine (tsum_congr (g := fun _ => (0 : ℝ)) fun v => ?_).trans tsum_zero
  have h := sum_f_le {v} (FinPlace.resPrime v).property (by simp)
  rw [sum_singleton, hd] at h
  exact ite_eq_right fun hv => (two_le_f hv).not_gt (Nat.lt_succ_of_le h)

/-- At residue degree at least two, the support cutoff `B²` forces `p^k ≤ B`. -/
private lemma resPow_le (hB : 0 < B) {v : Place K} (hv : ¬ v.asIdeal.absNorm.Prime)
    {k : ℕ} (hk : ((v.asIdeal.absNorm ^ k : ℕ) : ℝ) ≤ B ^ 2) :
    (FinPlace.resPrime v).val ^ k ≤ ⌊B⌋₊ := by
  apply Nat.le_floor
  refine le_of_sq_le_sq (le_trans ?_ hk) hB.le
  rw [← Nat.cast_pow, Nat.cast_le, FinPlace.absNorm_eq, ← pow_mul, ← pow_mul, mul_comm k]
  exact pow_le_pow_right₀ (FinPlace.resPrime v).property.one_le (Nat.mul_le_mul_right _ (two_le_f hv))

private lemma high_perPlace_le (hB : 0 < B) {v : Place K} (hv : ¬ v.asIdeal.absNorm.Prime)
    {p : ℕ} (hvp : (FinPlace.resPrime v).val = p) :
    perPlace B v ≤ 3/4 * (FinPlace.f v : ℝ) * (↑(p.log ⌊B⌋₊) * Real.log p) := by
  unfold perPlace
  rw [tsum_eq_sum (s := range (p.log ⌊B⌋₊))]
  · have hl := Real.log_nonneg (show (1 : ℝ) ≤ v.asIdeal.absNorm by exact_mod_cast (norm_gt v).le)
    refine (sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (weight_le hB _) hl)).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul, FinPlace.absNorm_eq, hvp, Nat.cast_pow, Real.log_pow]
    exact le_of_eq (by ring)
  · intro j hj
    have ht : B ^ 2 < ((v.asIdeal.absNorm ^ (j+1) : ℕ) : ℝ) := by
      by_contra! h
      have hlog := Nat.le_log_of_pow_le (FinPlace.resPrime v).property.one_lt (resPow_le hB hv h)
      rw [hvp] at hlog
      exact hj (mem_range.mpr hlog)
    rw [weight_zero hB ht, mul_zero]

private lemma high_fiber_le (hB : 0 < B) (s : Finset (Place K)) {p : ℕ} (hp : p.Prime)
    (hs : ∀ v ∈ s, ¬ v.asIdeal.absNorm.Prime) (hs' : ∀ v ∈ s, (FinPlace.resPrime v).val = p) :
    ∑ v ∈ s, perPlace B v ≤ 3/4 * (finrank ℚ K : ℝ) * (↑(p.log ⌊B⌋₊) * Real.log p) := by
  refine (sum_le_sum fun v hv => high_perPlace_le hB (hs v hv) (hs' v hv)).trans ?_
  rw [← sum_mul, ← mul_sum, ← Nat.cast_sum]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (sum_f_le s hp hs')) (by norm_num))
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hp.one_le)))

variable (K) in
/-- Total contribution of places of residue degree greater than one. -/
lemma high_le (hB : 1 ≤ B) : high K B ≤ 3/4 * (finrank ℚ K : ℝ) * Chebyshev.psi B := by
  have hB' := zero_lt_one.trans_le hB
  have hfin := finite_places (K := K) (B ^ 2)
  let T := hfin.toFinset.filter fun v => ¬ v.asIdeal.absNorm.Prime
  have heq : high K B = ∑ v ∈ T, perPlace B v := by
    unfold high selected
    rw [tsum_eq_sum (s := T)]
    · exact sum_congr rfl fun _ hv => ite_eq_left (mem_filter.mp hv).2
    · intro v hv
      split
      · rename_i hp
        exact perPlace_zero hB' (lt_of_not_ge fun h =>
          hv (mem_filter.mpr ⟨hfin.mem_toFinset.mpr h, hp⟩))
      · rfl
  have hmap : ∀ v ∈ T, (FinPlace.resPrime v).val ∈ Nat.primesLE ⌊B⌋₊ := by
    intro v hv
    obtain ⟨hvS, hv'⟩ := mem_filter.mp hv
    have hnorm : (v.asIdeal.absNorm : ℝ) ≤ B ^ 2 := hfin.mem_toFinset.mp hvS
    refine Nat.mem_primesLE.mpr ⟨?_, (FinPlace.resPrime v).property⟩
    simpa only [pow_one] using resPow_le hB' hv' (k := 1) (by rwa [pow_one])
  rw [heq, ← sum_fiberwise_of_maps_to hmap, Chebyshev.psi_eq_psi_coe_floor B,
    Chebyshev.psi_eq_sum_mul_log_prime, mul_sum]
  exact sum_le_sum fun p hp => high_fiber_le hB' _ (Nat.prime_of_mem_primesLE hp)
    (fun _ hv => (mem_filter.mp (mem_filter.mp hv).1).2) (fun _ hv => (mem_filter.mp hv).2)

end TorsionFields.PrimeEstimate
