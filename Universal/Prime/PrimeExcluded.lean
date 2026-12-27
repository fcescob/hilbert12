import Universal.Prime.Masses
import Universal.RayLogBound

noncomputable section
namespace TorsionFields.PrimeEstimate
open NumberField Finset UniqueFactorizationMonoid
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {B : ℝ} {I : Ideal (𝓞 K)}

/-- At one place only powers with exponent at most `2 log B / log Q` contribute. -/
lemma perPlace_le (hB : 1 ≤ B) (v : Place K) : perPlace B v ≤ 3/2 * Real.log B := by
  have hB' := zero_lt_one.trans_le hB
  have hQ : (1 : ℝ) < v.asIdeal.absNorm := by exact_mod_cast norm_gt v
  have hlog := Real.log_pos hQ
  let r := 2 * Real.log B / Real.log v.asIdeal.absNorm
  have hr : 0 ≤ r := div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hB)) hlog.le
  rw [perPlace, tsum_eq_sum (s := range ⌊r⌋₊)]
  · refine (sum_le_card_nsmul _ _ (Real.log v.asIdeal.absNorm * (3/4))
      (fun _ _ => mul_le_mul_of_nonneg_left (weight_le hB' _) hlog.le)).trans ?_
    rw [card_range, nsmul_eq_mul, ← mul_assoc]
    linarith only [(le_div_iff₀ hlog).mp (Nat.floor_le hr)]
  · intro j hj
    have hj' : r < ((j+1 : ℕ) : ℝ) :=
      Nat.lt_of_floor_lt (Nat.lt_succ_of_le (not_lt.mp (mt mem_range.mpr hj)))
    have hp : B^2 < ((v.asIdeal.absNorm ^ (j+1) : ℕ) : ℝ) := by
      rw [Nat.cast_pow, ← Real.log_lt_log_iff (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Nat.cast_ofNat]
      exact (div_lt_iff₀ hlog).mp hj'
    rw [weight_zero hB' hp, mul_zero]

/-- The excluded primes are among the distinct prime ideal divisors of `I`. -/
lemma excluded_le (hB : 1 ≤ B) (hI : I ≠ ⊥) :
    excluded B I ≤ (3/2 : ℝ) * Real.log B * Real.log I.absNorm / 0.69 := by
  have hs := selected_finite (zero_lt_one.trans_le hB) (fun v : Place K => I ≤ v.asIdeal)
  have hmem (v : Place K) (hv : v ∈ hs.toFinset) : I ≤ v.asIdeal := by
    have h := hs.mem_toFinset.mp hv
    by_contra hn
    exact h (ite_eq_right hn)
  have hcard : hs.toFinset.card ≤ Ground.ω I := by
    refine card_le_card_of_injOn (fun v : Place K => v.asIdeal) ?_ ?_
    · intro v hv
      exact Multiset.mem_toFinset.mpr ((Ideal.mem_normalizedFactors_iff hI).mpr
        ⟨v.isPrime, hmem v hv⟩)
    · intro v _ w _ h
      dsimp only at h
      ext
      rw [h]
  have hlog := (mul_le_mul_of_nonneg_left
    (show (0.69 : ℝ) ≤ Real.log 2 by linarith only [Real.log_two_gt_d9])
    (Nat.cast_nonneg (Ground.ω I))).trans (Ground.omega_mul_log_two_le hI)
  have hcount : (hs.toFinset.card : ℝ) ≤ Real.log I.absNorm / 0.69 :=
    (Nat.cast_le.mpr hcard).trans ((le_div_iff₀ (by norm_num : (0 : ℝ) < 0.69)).mpr hlog)
  rw [excluded, selected, tsum_eq_sum' hs.coe_toFinset.ge]
  refine (sum_le_card_nsmul _ _ (3/2 * Real.log B) fun v hv => ?_).trans ?_
  · rw [ite_eq_left (hmem v hv)]
    exact perPlace_le hB v
  · rw [nsmul_eq_mul, mul_comm, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hcount (mul_nonneg (by norm_num) (Real.log_nonneg hB))

/-- High-degree primes dividing `I` can be counted in both error terms. -/
lemma tsum_perPlace_le (hB : 0 < B) (I : Ideal (𝓞 K)) :
    (∑' v : Place K, perPlace B v) ≤ ordinary B I + high K B + excluded B I := by
  have h : Summable (perPlace (K := K) B) := summable_of_hasFiniteSupport (perPlace_finite hB)
  have hs (P : Place K → Prop) : Summable (fun v => if P v then perPlace B v else 0) :=
    summable_of_hasFiniteSupport (selected_finite hB P)
  have ho := hs (fun v => v.asIdeal.absNorm.Prime ∧ ¬ I ≤ v.asIdeal)
  have hh := hs (fun v => ¬ v.asIdeal.absNorm.Prime)
  have he := hs (fun v => I ≤ v.asIdeal)
  rw [ordinary, high, excluded, selected, selected, selected, ← ho.tsum_add hh,
    ← (ho.add hh).tsum_add he]
  refine h.tsum_le_tsum ?_ ((ho.add hh).add he)
  intro v
  by_cases hp : v.asIdeal.absNorm.Prime <;> by_cases hi : I ≤ v.asIdeal <;>
    simp [hp, hi, perPlace_nonneg hB v]

end TorsionFields.PrimeEstimate
