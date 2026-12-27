import Universal.Sieve
import Universal.Artin

/-! Distinct prime divisors in the explicit-formula error term. -/
noncomputable section
namespace TorsionFields.Ground
open NumberField UniqueFactorizationMonoid
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {I : Ideal (𝓞 K)}

/-- The number of distinct prime ideal divisors. -/
def ω (I : Ideal (𝓞 K)) : ℕ := (normalizedFactors I).toFinset.card

lemma two_pow_omega_le_absNorm (hI : I ≠ ⊥) : 2 ^ ω I ≤ I.absNorm := by
  have hdvd := (normalizedFactors I).toFinset_prod_dvd_prod
  rw [Ideal.prod_normalizedFactors_eq_self hI] at hdvd
  have hpos := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hI)
  have h := Nat.le_of_dvd hpos (map_dvd Ideal.absNorm hdvd)
  rw [map_prod] at h
  refine le_trans ?_ h
  rw [ω, ← Finset.prod_const]
  refine Finset.prod_le_prod fun P hP => ?_
  have hp := prime_of_normalized_factor P (Multiset.mem_toFinset.mp hP)
  have h0 : P.absNorm ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp hp.ne_zero
  have h1 : P.absNorm ≠ 1 := mt Ideal.absNorm_eq_one_iff.mp (Ideal.isPrime_of_prime hp).ne_top
  change 2 ≤ P.absNorm
  omega

lemma omega_mul_log_two_le (hI : I ≠ ⊥) :
    (ω I : ℝ) * Real.log 2 ≤ Real.log (I.absNorm : ℝ) := by
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) (by exact_mod_cast two_pow_omega_le_absNorm hI)

end TorsionFields.Ground
