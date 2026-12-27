import Hilbert12

/-! Raising a principal ray element to a prime-to-`p` power absorbs every increase
of conductor away from `p`. The power can be chosen uniformly over the ray. -/
noncomputable section
namespace TorsionFields.Geometry.ConductorPower
open Hilbert12 Hilbert12.NyllBridge Hilbert12.SignedIntersection NumberField IsDedekindDomain
open scoped Classical

section Local

variable {R : Type*} [Ring R] {I : Ideal R} [I.IsTwoSided] {x y : R} {q : ℕ}

/-- The factor left after dividing `x^q - y^q` by `x - y` reduces to `q y^(q-1)`.
The two-sided version also applies to the principal congruence filtration of matrices. -/
theorem pow_sub_pow_mem (h : Commute x y) (hx : x - y ∈ I) (hq : (q : R) ∈ I)
    (n : ℕ) : x ^ (q ^ n) - y ^ (q ^ n) ∈ I ^ (n + 1) := by
  induction n with
  | zero => simpa only [pow_zero, pow_one, Nat.zero_add, Submodule.pow_one] using hx
  | succ n ih =>
    have he := Ideal.Quotient.eq.mpr hx
    have hz : (q : R ⧸ I) = 0 := by
      simpa only [map_natCast] using Ideal.Quotient.eq_zero_iff_mem.mpr hq
    rw [pow_succ q, pow_mul, pow_mul, ← (h.pow_pow _ _).geom_sum₂_mul, Ideal.IsTwoSided.pow_succ]
    refine Ideal.mul_mem_mul ?_ ih
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum]
    calc
      _ = ∑ _i ∈ Finset.range q, ((Ideal.Quotient.mk I y) ^ (q ^ n)) ^ (q - 1) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [map_mul, map_pow, map_pow, map_pow, map_pow, he, ← pow_add]
        rw [show i + (q - 1 - i) = q - 1 by have := Finset.mem_range.mp hi; omega]
      _ = 0 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hz, zero_mul]

/-- Congruence is preserved if a working exponent is replaced by any multiple. -/
theorem pow_sub_pow_mem_of_dvd {a b : ℕ} (h : x ^ a - y ^ a ∈ I) (hab : a ∣ b) :
    x ^ b - y ^ b ∈ I := by
  obtain ⟨k, rfl⟩ := hab
  rw [← Ideal.Quotient.eq, pow_mul, pow_mul, map_pow _ (x ^ a), map_pow _ (y ^ a),
    Ideal.Quotient.eq.mpr h]

end Local

variable {K : Type} [Field K] [NumberField K] {p : ℕ}

/-- Residue characteristic at a finite place. -/
def residueChar (v : HeightOneSpectrum (𝓞 K)) : ℕ := ringChar (𝓞 K ⧸ v.asIdeal)

theorem residueChar_prime (v : HeightOneSpectrum (𝓞 K)) : (residueChar v).Prime :=
  CharP.char_is_prime (𝓞 K ⧸ v.asIdeal) _

omit [NumberField K] in
theorem residueChar_mem (v : HeightOneSpectrum (𝓞 K)) : (residueChar v : 𝓞 K) ∈ v.asIdeal := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
  exact CharP.cast_eq_zero _ (ringChar _)

omit [NumberField K] in
/-- No unramifiedness or odd residue characteristic is needed. -/
theorem pow_residueChar_sub_one_mem (v : HeightOneSpectrum (𝓞 K)) {x : 𝓞 K}
    (hx : x - 1 ∈ v.asIdeal) (n : ℕ) : x ^ (residueChar v ^ n) - 1 ∈ v.asIdeal ^ (n + 1) := by
  simpa only [one_pow] using pow_sub_pow_mem (Commute.one_right x) hx (residueChar_mem v) n

private theorem valuation_fraction (v : HeightOneSpectrum (𝓞 K)) {x y : 𝓞 K} {α : K}
    (ha : α = algebraMap (𝓞 K) K x / algebraMap (𝓞 K) K y)
    (hy : y ≠ 0) (hu : v.intValuation y = 1) (r : ℕ) :
    v.valuation K (α ^ r - 1) = v.intValuation (x ^ r - y ^ r) := by
  have hyK : algebraMap (𝓞 K) K y ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr hy
  rw [ha, div_pow, div_sub_one (pow_ne_zero _ hyK), ← map_pow, ← map_pow, ← map_sub,
    map_div₀, v.valuation_of_algebraMap, v.valuation_of_algebraMap, map_pow, hu, one_pow, div_one]

/-- One exponent works for all fractional ratios in the shallow signed ray. At places
over `p` only the target's actual depth is required. All other depths are arbitrary. -/
theorem exists_ray_power_of_local (hp : p.Prime) {b m : Modulus K}
    (hs : (finiteExponents m).support ⊆ (finiteExponents b).support)
    (hsign : m.realPlaces ⊆ b.realPlaces) :
    ∃ r : ℕ, 0 < r ∧ r.Coprime p ∧ ∀ α : K, RayCongruentOne b α →
      (∀ v ∈ (finiteExponents m).support, (p : 𝓞 K) ∈ v.asIdeal →
        v.valuation K (α - 1) ≤ WithZero.exp (-(finiteExponents m v : ℤ))) →
      RayCongruentOne m (α ^ r) := by
  let S := (finiteExponents m).support.filter fun v => (p : 𝓞 K) ∉ v.asIdeal
  let f (v : HeightOneSpectrum (𝓞 K)) := residueChar v ^ finiteExponents m v
  let r := ∏ v ∈ S, f v
  refine ⟨r, Finset.prod_pos fun v _ => pow_pos (residueChar_prime v).pos _,
    Nat.coprime_prod_left_iff.mpr ?_, ?_⟩
  · intro v hv
    apply Nat.Coprime.pow_left
    refine (Nat.coprime_primes (residueChar_prime v) hp).mpr fun he => ?_
    exact (Finset.mem_filter.mp hv).2 (he ▸ residueChar_mem v)
  intro α hα hd
  rw [rayCongruentOne_iff_valuations]
  refine ⟨⟨pow_ne_zero _ (rayCongruentOne_ne_zero hα), ?_⟩, fun w hw => ?_⟩
  · intro v hv
    obtain ⟨x, y, -, hy, ha, hu, hxy⟩ := hα.1
    have hvy := quotient_unit_valuation b y hu v (hs hv)
    rw [valuation_fraction v ha hy hvy, v.intValuation_le_pow_iff_mem]
    by_cases h : (p : 𝓞 K) ∈ v.asIdeal
    · have h₁ := hd v hv h
      rw [← pow_one α, valuation_fraction v ha hy hvy, v.intValuation_le_pow_iff_mem] at h₁
      exact pow_sub_pow_mem_of_dvd h₁ (one_dvd r)
    · have h₁ : x - y ∈ v.asIdeal :=
        Ideal.dvd_iff_le.mp ((mem_finiteExponents_support b v).mp (hs hv)) hxy
      have h₂ := pow_sub_pow_mem (Commute.all x y) h₁ (residueChar_mem v) (finiteExponents m v)
      exact pow_sub_pow_mem_of_dvd (Ideal.pow_le_pow_right (Nat.le_succ _) h₂)
        (Finset.dvd_prod_of_mem f (Finset.mem_filter.mpr ⟨hv, h⟩))
  · rw [map_pow]
    exact pow_pos (hα.2 w (hsign hw)) _

/-- Version for two signed moduli, with the input already deep enough above `p`. -/
theorem exists_ray_power_of_depth (hp : p.Prime) {b m : Modulus K}
    (hs : (finiteExponents m).support ⊆ (finiteExponents b).support)
    (hsign : m.realPlaces ⊆ b.realPlaces)
    (hd : ∀ v : HeightOneSpectrum (𝓞 K), (p : 𝓞 K) ∈ v.asIdeal →
      finiteExponents m v ≤ finiteExponents b v) :
    ∃ r : ℕ, 0 < r ∧ r.Coprime p ∧ ∀ α : K, RayCongruentOne b α → RayCongruentOne m (α ^ r) := by
  obtain ⟨r, hr, hc, h⟩ := exists_ray_power_of_local hp hs hsign
  refine ⟨r, hr, hc, fun α ha => h α ha fun v hv hvp => ?_⟩
  exact (((rayCongruentOne_iff_valuations b α).mp ha).1.2 v (hs hv)).trans
    (WithZero.exp_le_exp.mpr (neg_le_neg (Int.ofNat_le.mpr (hd v hvp))))

/-- A common depth at the places above `p`; no conditions at the other places. -/
def AtPrime (p N : ℕ) (α : K) : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 K), (p : 𝓞 K) ∈ v.asIdeal →
    v.valuation K (α - 1) ≤ WithZero.exp (-(N : ℤ))

/-- Taking the maximum over the target support gives a uniform `p`-adic precision. -/
theorem exists_ray_power (hp : p.Prime) {b m : Modulus K}
    (hs : (finiteExponents m).support ⊆ (finiteExponents b).support)
    (hsign : m.realPlaces ⊆ b.realPlaces) :
    ∃ N r : ℕ, 0 < r ∧ r.Coprime p ∧ ∀ α : K, RayCongruentOne b α →
      AtPrime p N α → RayCongruentOne m (α ^ r) := by
  obtain ⟨r, hr, hc, h⟩ := exists_ray_power_of_local hp hs hsign
  refine ⟨(finiteExponents m).support.sup (finiteExponents m), r, hr, hc,
    fun α ha hd => h α ha fun v hv hvp => ?_⟩
  exact (hd v hvp).trans (WithZero.exp_le_exp.mpr (neg_le_neg
    (Int.ofNat_le.mpr (Finset.le_sup (f := finiteExponents m) hv))))

#print axioms pow_residueChar_sub_one_mem
#print axioms exists_ray_power_of_depth
#print axioms exists_ray_power
end TorsionFields.Geometry.ConductorPower
