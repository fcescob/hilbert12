import Research.Geometry.Periodic

namespace TorsionFields.Geometry.Dyadic
open Hilbert12.RationalProofParts NumberField
open scoped nonZeroDivisors

theorem absNorm_span (n : ℕ) : (Ideal.span {(n : 𝓞 ℚ)}).absNorm = n := by
  rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, Module.finrank_self, pow_one]

theorem exists_ideal (n : ℕ) (h : 0 < n) : ∃ a : Id ℚ, Ideal.absNorm a.val = n := by
  have hn : Ideal.span {(n : 𝓞 ℚ)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot, Nat.cast_eq_zero]
    exact h.ne'
  exact ⟨⟨_, mem_nonZeroDivisors_iff_ne_zero.mpr hn⟩, absNorm_span n⟩

theorem absNorm_primeId (v : Place ℚ) : Ideal.absNorm (primeId v).val = norm v := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  rfl

theorem norm_prime (v : Place ℚ) : (norm v).Prime := by
  rw [← absNorm_primeId, Nat.prime_iff]
  change Prime v.asIdeal.absNorm
  have h0 : v.asIdeal.absNorm ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot
  have hp : Prime (v.asIdeal.absNorm : 𝓞 ℚ) := by
    rw [← Ideal.span_singleton_prime (Nat.cast_ne_zero.mpr h0),
      rank_one_ideal_eq_span_absNorm (Module.finrank_self ℚ) _ v.ne_bot]
    exact v.isPrime
  have of_dvd {m n : ℕ} (h : (m : 𝓞 ℚ) ∣ (n : 𝓞 ℚ)) : m ∣ n := by
    simpa only [absNorm_span] using map_dvd Ideal.absNorm
      (Ideal.span_singleton_dvd_span_singleton_iff_dvd.mpr h)
  refine ⟨h0, fun h => v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp (Nat.isUnit_iff.mp h)), ?_⟩
  intro a b hab
  have hd : (v.asIdeal.absNorm : 𝓞 ℚ) ∣ ((a * b : ℕ) : 𝓞 ℚ) :=
    map_dvd (Nat.castRingHom (𝓞 ℚ)) hab
  rw [Nat.cast_mul] at hd
  exact (hp.dvd_or_dvd hd).imp of_dvd of_dvd

#print axioms absNorm_span
#print axioms exists_ideal
#print axioms absNorm_primeId
#print axioms norm_prime
end TorsionFields.Geometry.Dyadic
