import Research.Combined.CMBase

noncomputable section
namespace TorsionFields.Combined
open Hilbert12 NumberField
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

/-- A quadratic automorphism cannot fix the squares of all algebraic integers:
subtract the identities at `x` and `x + 1`, then pass to the fraction field. -/
private lemma exists_moved_square (hK : ImaginaryQuadratic K) :
    ∃ (σ : 𝓞 K ≃+* 𝓞 K) (ω : 𝓞 K), ω ^ 2 ≠ σ ω ^ 2 := by
  have : Algebra.IsQuadraticExtension ℚ K := ⟨hK.1⟩
  have : Nontrivial (K ≃ₐ[ℚ] K) := Finite.one_lt_card_iff_nontrivial.mp (by
    rw [IsGalois.card_aut_eq_finrank, hK.1]; decide)
  obtain ⟨τ, hτ⟩ := exists_ne (1 : K ≃ₐ[ℚ] K)
  let σ := RingOfIntegers.mapRingEquiv τ.toRingEquiv
  refine ⟨σ, ?_⟩
  by_contra! h
  have hfix (x : 𝓞 K) : σ x = x := by
    have h' := h (x + 1)
    rw [map_add, map_one] at h'
    apply mul_left_cancel₀ (two_ne_zero : (2 : 𝓞 K) ≠ 0)
    linear_combination h x - h'
  have e : τ.toRingEquiv.toRingHom = RingHom.id K :=
    IsFractionRing.ringHom_ext (A := 𝓞 K) fun x =>
      congrArg (algebraMap (𝓞 K) K) (hfix x)
  exact hτ (AlgEquiv.ext fun x => DFunLike.congr_fun e x)

private lemma maximal_of_prime_norm {p : ℕ} (hp : p.Prime) {P : Ideal (𝓞 K)}
    (hP : P.absNorm = p) : P.IsMaximal := by
  have h : P.IsPrime := Ideal.isPrime_of_irreducible_absNorm (by
    rw [hP]; exact (Nat.irreducible_iff_nat_prime _).mpr hp)
  exact h.isMaximal (fun he => hp.ne_zero (hP.symm.trans (Ideal.absNorm_eq_zero_iff.mpr he)))

/-- Dividing `(p)` by `P` leaves an ideal of norm `p`, hence a maximal ideal.
Any other prime over `p` must be that complementary factor. -/
private lemma quadratic_prime_factor (hK : ImaginaryQuadratic K) {p : ℕ} (hp : p.Prime)
    {P Q : Ideal (𝓞 K)} (hP : P.absNorm = p) (hQ : Q.IsPrime)
    (hpQ : (p : 𝓞 K) ∈ Q) (hne : P ≠ Q) : Ideal.span {(p : 𝓞 K)} = P * Q := by
  have hpP : (p : 𝓞 K) ∈ P := hP ▸ P.absNorm_mem
  obtain ⟨R, hR⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem P).mpr hpP)
  have hn := congrArg Ideal.absNorm hR
  rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, hK.1, sq, map_mul, hP] at hn
  have hRn : R.absNorm = p := (mul_left_cancel₀ hp.ne_zero hn).symm
  have hle : P * R ≤ Q := by rwa [← hR, Ideal.span_singleton_le_iff_mem]
  have hRQ := (hQ.mul_le.mp hle).resolve_left fun he =>
    hne ((maximal_of_prime_norm hp hP).eq_of_le hQ.ne_top he)
  rw [hR, (maximal_of_prime_norm hp hRn).eq_of_le hQ.ne_top hRQ]

private lemma residue_representative {p : ℕ} (hp : p.Prime) {P : Ideal (𝓞 K)}
    (hP : P.absNorm = p) {x : 𝓞 K} (hx : x ∉ P) :
    ∃ n : ℕ, 0 < n ∧ n < p ∧ Ideal.Quotient.mk P x = Ideal.Quotient.mk P (n : 𝓞 K) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Finite (𝓞 K ⧸ P) := (Ideal.absNorm_ne_zero_iff P).mp (hP ▸ hp.ne_zero)
  let := Fintype.ofFinite (𝓞 K ⧸ P)
  let e := ZMod.ringEquivOfPrime (𝓞 K ⧸ P) hp (by
    rwa [← Nat.card_eq_fintype_card, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply])
  obtain ⟨y, hy⟩ := e.surjective (Ideal.Quotient.mk P x)
  refine ⟨y.val, Nat.pos_of_ne_zero ((ZMod.val_ne_zero y).mpr ?_), y.val_lt, ?_⟩
  · intro he
    exact hx (Ideal.Quotient.eq_zero_iff_mem.mp (by rw [← hy, he, map_zero]))
  · rw [← hy, map_natCast, ← map_natCast e, ZMod.natCast_zmod_val]

variable [Algebra K ℂ]

private lemma centered_integer_unit {V : ValuationSubring ℂ} {P : Ideal (𝓞 K)}
    (hV : Centered V P) {x : 𝓞 K} (hx : x ∉ P) :
    V.valuation (algebraMap K ℂ (x : K)) = 1 := by
  refine le_antisymm ?_ (not_lt.mp (mt (hV x).mp hx))
  exact (Valuation.integer.integers V.valuation).isIntegral_iff_v_le_one.mp
    (map_isIntegral_int (algebraMap K ℂ) x.isIntegral_coe).tower_top

/-- A single multiplier works at all sufficiently large degree-one primes.
The integer `n` represents its conjugate at `P`; thus `ω - n` lies in the other
prime above `p` while `ω² - n²` is a unit at `P`. -/
theorem exists_primeDirection (hK : ImaginaryQuadratic K) :
    ∃ ω : 𝓞 K, ω ≠ 0 ∧ ∃ N : ℕ, ∀ p : ℕ, p.Prime → N < p →
      ∀ P : Ideal (𝓞 K), P.absNorm = p → ∀ V : ValuationSubring ℂ, Centered V P →
        ∃ n : ℕ, 0 < n ∧ n < p ∧
          V.valuation (algebraMap K ℂ (ω : K)) = 1 ∧
          V.valuation ((algebraMap K ℂ (ω : K)) ^ 2 - (n : ℂ) ^ 2) = 1 ∧
          ∀ a ∈ P, (p : 𝓞 K) ∣ a * (ω - (n : 𝓞 K)) := by
  obtain ⟨σ, ω, hs⟩ := exists_moved_square hK
  have hw : ω ≠ 0 := by intro he; simp [he] at hs
  let D := ω * σ ω * (ω ^ 2 - σ ω ^ 2)
  have hD : D ≠ 0 := mul_ne_zero (mul_ne_zero hw (map_ne_zero_iff σ σ.injective |>.mpr hw))
    (sub_ne_zero.mpr hs)
  refine ⟨ω, hw, (Ideal.span {D}).absNorm, ?_⟩
  intro p hp hlarge P hP V hV
  have hbad : D ∉ P := by
    intro h
    apply (not_le_of_gt hlarge)
    rw [← hP]
    apply Nat.le_of_dvd _ (Ideal.absNorm_dvd_absNorm_of_le
      ((Ideal.span_singleton_le_iff_mem P).mpr h))
    exact Nat.pos_of_ne_zero fun hz => hD (Ideal.span_singleton_eq_bot.mp
      (Ideal.absNorm_eq_zero_iff.mp hz))
  have hprod : ω * σ ω ∉ P := fun h => hbad (P.mul_mem_right _ h)
  have hwP : ω ∉ P := fun h => hprod (P.mul_mem_right _ h)
  have hσP : σ ω ∉ P := fun h => hprod (P.mul_mem_left _ h)
  have hsP : ω ^ 2 - σ ω ^ 2 ∉ P := fun h => hbad (P.mul_mem_left _ h)
  obtain ⟨n, hn0, hnp, hn⟩ := residue_representative hp hP hσP
  have hunit : ω ^ 2 - (n : 𝓞 K) ^ 2 ∉ P := by
    intro h
    apply hsP
    rw [← Ideal.Quotient.eq, map_pow, map_pow, hn, ← map_pow, ← map_pow]
    exact Ideal.Quotient.eq.mpr h
  refine ⟨n, hn0, hnp, centered_integer_unit hV hwP, ?_, ?_⟩
  · simpa only [RingOfIntegers.coe_eq_algebraMap, map_sub, map_pow, map_natCast] using
      centered_integer_unit hV hunit
  · let Q := P.comap σ.toRingHom
    have hQ : Q.IsPrime := (maximal_of_prime_norm hp hP).isPrime.comap σ.toRingHom
    have hpQ : (p : 𝓞 K) ∈ Q := by
      rw [Ideal.mem_comap, map_natCast, ← hP]
      exact P.absNorm_mem
    have hwQ : ω - (n : 𝓞 K) ∈ Q := by
      change σ (ω - (n : 𝓞 K)) ∈ P
      rw [map_sub, map_natCast]
      exact Ideal.Quotient.eq.mp hn
    have hne : P ≠ Q := by
      intro he
      have h : ω - (n : 𝓞 K) ∈ P := he.symm ▸ hwQ
      exact hunit (by rw [sq_sub_sq]; exact P.mul_mem_left _ h)
    intro a ha
    rw [← Ideal.mem_span_singleton, quadratic_prime_factor hK hp hP hQ hpQ hne]
    exact Ideal.mul_mem_mul ha hwQ

end TorsionFields.Combined
