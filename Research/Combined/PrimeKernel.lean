import Research.Combined.PrimeDirection
import Research.Combined.OmegaShift
import Research.Combined.PrimeIndex
import Research.Combined.LargePoint
import Research.Combined.LargeMultiples

noncomputable section
namespace TorsionFields.Combined
open Hilbert12 Hilbert12.CM NumberField IsLocalRing
open scoped nonZeroDivisors

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    {I : Fractional K} {s : ℂ} {L M : PeriodPair} {V : ValuationSubring ℂ}

private lemma integer_preserves_periods (hL : IdealPeriods I s L) (a : 𝓞 K) :
    ∀ z ∈ L.lattice, algebraMap K ℂ (a : K) * z ∈ L.lattice := by
  intro z hz
  change z ∈ (L.lattice : Set ℂ) at hz
  rw [hL] at hz
  obtain ⟨x, hx, rfl⟩ := hz
  change _ ∈ (L.lattice : Set ℂ)
  rw [hL]
  refine ⟨a • x, (I : Submodule (𝓞 K) K).smul_mem a hx, ?_⟩
  dsimp only
  rw [Algebra.smul_def, map_mul, mul_left_comm s, RingOfIntegers.coe_eq_algebraMap]

/-- The divisibility condition on the direction sends the full `p`-torsion into
    the kernel belonging to `P`. -/
private lemma direction_mem {P : Ideal (𝓞 K)} (hp : P.absNorm.Prime)
    (hL : IdealPeriods I s L) (hM : IdealPeriods (I / (P : Fractional K)) s M)
    {d : 𝓞 K} (hd : ∀ a ∈ P, (P.absNorm : 𝓞 K) ∣ a * d)
    {t : ℂ} (ht : (P.absNorm : ℂ) * t ∈ L.lattice) :
    algebraMap K ℂ (d : K) * t ∈ M.lattice := by
  have hP : (P : Fractional K) ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr
    (mt Ideal.absNorm_eq_zero_iff.mpr hp.ne_zero)
  have hpK : (P.absNorm : K) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpC : (P.absNorm : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  change _ ∈ (L.lattice : Set ℂ) at ht
  rw [hL] at ht
  obtain ⟨x, hx, he⟩ := ht
  change _ ∈ (M.lattice : Set ℂ)
  rw [hM]
  refine ⟨(d : K) * (x / P.absNorm), ?_, ?_⟩
  · apply (FractionalIdeal.mem_div_iff_of_ne_zero hP).mpr
    intro y hy
    obtain ⟨a, ha, rfl⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 K)⁰).mp hy
    obtain ⟨b, hb⟩ := hd a ha
    rw [mul_comm _ (algebraMap (𝓞 K) K a), ← mul_assoc, RingOfIntegers.coe_eq_algebraMap,
      ← map_mul, hb, map_mul, map_natCast, mul_comm (P.absNorm : K), mul_assoc,
      mul_div_cancel₀ _ hpK, ← Algebra.smul_def]
    exact (I : Submodule (𝓞 K) K).smul_mem b hx
  · dsimp only at he ⊢
    rw [map_mul, map_div₀, map_natCast, mul_left_comm s, ← mul_div_assoc, he,
      mul_div_cancel_left₀ _ hpC]

private lemma off_of_large {z : ℂ} (h : 1 < V.valuation (L.weierstrassP z)) : z ∉ L.lattice := by
  intro hz
  have he : L.weierstrassP z = 0 := L.weierstrassP_coe ⟨z, hz⟩
  simp [he] at h

/-- Equal coordinates would make the inverse squares congruent, hence also the
    squares after multiplication by the integral product. -/
private lemma distinct_coordinates {α x y z : ℂ} {n : ℕ} (hα : α ≠ 0) (hn : 0 < n)
    (hu : V.valuation α = 1) (hd : V.valuation (α ^ 2 - (n : ℂ) ^ 2) = 1)
    (hx : V.valuation (x / z - (α ^ 2)⁻¹) < 1)
    (hy : V.valuation (y / z - ((n : ℂ) ^ 2)⁻¹) < 1) : x ≠ y := by
  rintro rfl
  have hs := V.valuation.map_sub_lt hx hy
  rw [sub_sub_sub_cancel_left] at hs
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hint : V.valuation ((n : ℂ) ^ 2 * α ^ 2) ≤ 1 := by
    rw [map_mul, map_pow, map_pow, hu, one_pow, mul_one]
    exact pow_le_one₀ zero_le ((V.valuation_le_one_iff _).mpr (natCast_mem V n))
  have h := (mul_le_of_le_one_left zero_le hint).trans_lt hs
  rw [← map_mul, show (n : ℂ) ^ 2 * α ^ 2 * (((n : ℂ) ^ 2)⁻¹ - (α ^ 2)⁻¹) =
    α ^ 2 - (n : ℂ) ^ 2 by field_simp, hd] at h
  exact lt_irrefl _ h

/-- Away from finitely many primes and denominators, every nonzero point in the
    prime-ideal kernel reduces to the origin at every valuation centered at that prime. -/
theorem prime_kernel (hK : ImaginaryQuadratic K) (_hI : I ≠ 0) (hs : s ≠ 0)
    (hL : IdealPeriods I s L) (h₂ : IsAlgebraic ℚ L.g₂) (h₃ : IsAlgebraic ℚ L.g₃) :
    ∃ N : ℕ, ∃ S : Finset ℂ, (∀ a ∈ S, IsAlgebraic ℚ a) ∧
      ∀ (P : Ideal (𝓞 K)) (M : PeriodPair) (V : ValuationSubring ℂ),
        P.absNorm.Prime → N < P.absNorm → IdealPeriods (I / (P : Fractional K)) s M →
        Centered V P → GoodCurve V L → (∀ a ∈ S, V.valuation a ≤ 1) →
        ∀ u ∈ M.lattice, u ∉ L.lattice → 1 < V.valuation (L.weierstrassP u) := by
  obtain ⟨ω, hω, N, hN⟩ := exists_primeDirection hK
  let α := algebraMap K ℂ (ω : K)
  have hα : α ≠ 0 := (map_ne_zero_iff _ (algebraMap K ℂ).injective).mpr
    (RingOfIntegers.coe_ne_zero_iff.mpr hω)
  obtain ⟨S, hS, hshift⟩ := omega_shift h₂ h₃ hα (integer_preserves_periods hL ω)
  refine ⟨max N 3, S, hS, ?_⟩
  intro P M V hp hlarge hM hV hg hint
  obtain ⟨hlt, hp3⟩ := max_lt_iff.mp hlarge
  have hvp : V.valuation (P.absNorm : ℂ) < 1 := by simpa using (hV _).mpr P.absNorm_mem
  let : Fact P.absNorm.Prime := ⟨hp⟩
  let : CharP (ResidueField V) P.absNorm := by
    apply (CharP.charP_iff_prime_eq_zero hp).mpr
    rw [← map_natCast (residue V) P.absNorm, residue_eq_zero_iff, V.valuation_lt_one_iff]
    simpa using hvp
  obtain ⟨n, hn, hnp, hu, hd, hdiv⟩ := hN _ hp hlt P rfl V hV
  obtain ⟨t, ht, hpt, hbig⟩ := hg.exists_large_point hp hp3 hvp
  obtain ⟨hrα, -, hbα⟩ := hshift V hg hu hint t ht hbig
  obtain ⟨hrn, hbn⟩ := hg.large_multiple hp3 ht hpt hbig hn hnp
  have hne := distinct_coordinates hα hn hu hd hrα hrn
  have hneg : 1 < V.valuation (L.weierstrassP (-((n : ℂ) * t))) := by
    rwa [L.weierstrassP_neg]
  let w := (α - (n : ℂ)) * t
  have hw : w ∈ M.lattice := by
    simpa only [w, α, RingOfIntegers.coe_eq_algebraMap, map_sub, map_natCast] using
      direction_mem hp hL hM hdiv hpt
  have hbw : 1 < V.valuation (L.weierstrassP w) := by
    dsimp only [w]
    rw [sub_mul, sub_eq_add_neg]
    exact hg.large_sum (off_of_large hbα) (off_of_large hneg) hbα hneg (by
      rwa [L.weierstrassP_neg])
  have hoff := off_of_large hbw
  have hpw := prime_killed (mt Ideal.absNorm_eq_zero_iff.mpr hp.ne_zero) hL hM hw
  intro u hum hul
  obtain ⟨m, hm, hmp, he⟩ := prime_reps_multiples hs hp hL hM hw hoff hum hul
  have heq : L.weierstrassP u = L.weierstrassP ((m : ℂ) * w) := by
    simpa using L.weierstrassP_add_coe ((m : ℂ) * w) ⟨_, he⟩
  rw [heq]
  exact (hg.large_multiple hp3 hoff hpw hbw hm hmp).2

end TorsionFields.Combined
