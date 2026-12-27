import Universal.GroundInteger
import Universal.Joint

/-! The finite modulus of §7.3. Its real part will consist of all real places.
The calculation uses the radical of the bad product, not the product itself. -/
noncomputable section
namespace TorsionFields.Ground
open NumberField IsDedekindDomain Finset Module
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {x : K} {k M : ℕ}

def bad (A : Budget.Data x) (M : ℕ) (e : Fin k → 𝓞 K) : 𝓞 K :=
  2 * A.D * M * ∏ i, e i

def sieve (A : Budget.Data x) (M : ℕ) (e : Fin k → 𝓞 K) : Ideal (𝓞 K) :=
  Ideal.span {(M : 𝓞 K)} ^ 2 * (Ideal.span {bad A M e}).radical

def full (I : Ideal (𝓞 K)) (A : Budget.Data x) (M : ℕ) (e : Fin k → 𝓞 K) : Ideal (𝓞 K) :=
  I * sieve A M e

def logBudget (I : Ideal (𝓞 K)) (A : Budget.Data x) (M k : ℕ) : ℝ :=
  Real.log ((discr K).natAbs * (I.absNorm : ℝ)) + (finrank ℚ K : ℝ) *
    (Real.log (2 * (A.D:ℝ)) + 3 * Real.log (M:ℝ) + (k:ℝ)^2 * Real.log (2 * (8*(A.H:ℝ))^k))

def primeBound (I : Ideal (𝓞 K)) (A : Budget.Data x) (M k : ℕ) : ℝ :=
  (5 * logBudget I A M k + 2 * finrank ℚ K + 5)^2

variable {A : Budget.Data x} {e : Fin k → 𝓞 K} {I : Ideal (𝓞 K)}

lemma not_mem_bad {v : HeightOneSpectrum (𝓞 K)} :
    bad A M e ∉ v.asIdeal ↔ (2 : 𝓞 K) ∉ v.asIdeal ∧ (A.D : 𝓞 K) ∉ v.asIdeal ∧
      (M : 𝓞 K) ∉ v.asIdeal ∧ ∀ i, e i ∉ v.asIdeal := by
  simp only [bad,v.isPrime.mul_mem_iff_mem_or_mem, v.isPrime.prod_mem_iff, mem_univ,
    true_and,not_or,not_exists,and_assoc]

lemma not_le_sieve {v : HeightOneSpectrum (𝓞 K)} :
    ¬sieve A M e ≤ v.asIdeal ↔ bad A M e ∉ v.asIdeal := by
  refine ⟨fun h hb => h (Ideal.mul_le_right.trans ?_),fun h hv => ?_⟩
  · exact v.isPrime.radical_le_iff.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hb)
  rcases v.isPrime.mul_le.mp hv with hM | hE
  · have hh : (M : 𝓞 K)^2 ∈ v.asIdeal := hM (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) _)
    exact (not_mem_bad.mp h).2.2.1 (v.isPrime.mem_of_pow_mem _ hh)
  · exact h (hE (Ideal.le_radical (Ideal.mem_span_singleton_self _)))

lemma not_le_full {v : HeightOneSpectrum (𝓞 K)} :
    ¬full I A M e ≤ v.asIdeal ↔ (¬I ≤ v.asIdeal) ∧ bad A M e ∉ v.asIdeal := by
  rw [full,v.isPrime.mul_le,not_or,not_le_sieve]

lemma le_sieve_pow (A : Budget.Data x) (M : ℕ) (e : Fin k → 𝓞 K)
    {v : HeightOneSpectrum (𝓞 K)} (hv : bad A M e ∈ v.asIdeal)
    {s : ℕ} (hs : v.asIdeal ^ s ∣ Ideal.span {(M : 𝓞 K)}) :
    v.asIdeal ^ (2*s+1) ∣ sieve A M e := by
  rw [sieve,pow_succ,Nat.mul_comm 2 s,pow_mul]
  refine mul_dvd_mul (pow_dvd_pow_of_dvd hs _) (Ideal.dvd_iff_le.mpr ?_)
  exact v.isPrime.radical_le_iff.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hv)

lemma bad_ne_zero [NeZero M] (A : Budget.Data x) (he : ∀ i, e i ≠ 0) : bad A M e ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr A.Dpos.ne'))
    (Nat.cast_ne_zero.mpr (NeZero.ne _))) (prod_ne_zero_iff.mpr fun i _ => he i)

lemma sieve_ne_bot [NeZero M] (A : Budget.Data x) (he : ∀ i, e i ≠ 0) : sieve A M e ≠ ⊥ := by
  rw [sieve,← Ideal.zero_eq_bot]
  refine mul_ne_zero (pow_ne_zero _ ?_) ?_
  · rw [Ideal.zero_eq_bot,Ne,Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr (NeZero.ne _)
  · intro h
    rw [Ideal.zero_eq_bot] at h
    have hb := Ideal.le_radical (Ideal.mem_span_singleton_self (bad A M e))
    rw [h,Ideal.mem_bot] at hb
    exact bad_ne_zero A he hb

lemma full_ne_bot [NeZero M] (hI : I ≠ ⊥) (A : Budget.Data x) (he : ∀ i, e i ≠ 0) :
    full I A M e ≠ ⊥ := by
  rw [full,← Ideal.zero_eq_bot]
  exact mul_ne_zero hI (sieve_ne_bot A he)

lemma full_norm [NeZero M] {a : Fin k → Block k}
    (he : ∀ i, e i ≠ 0) (hn : ∀ i, NormBound A (a i) (e i)) :
    (full I A M e).absNorm ≤ I.absNorm * (M ^ finrank ℚ K)^2 *
      ((2*A.D*M)^finrank ℚ K * (2*(8*A.H)^k)^(finrank ℚ K*k^2)) := by
  have hrad := Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_radical (I := Ideal.span {bad A M e}))
  have hpos : 0 < (Ideal.span {bad A M e}).absNorm := Nat.pos_of_ne_zero (by
    rw [Ne,Ideal.absNorm_eq_zero_iff,Ideal.span_singleton_eq_bot]
    exact bad_ne_zero _ he)
  rw [full,sieve,map_mul,map_mul,map_pow,Ideal.absNorm_span_natCast,RingOfIntegers.rank,← mul_assoc]
  refine Nat.mul_le_mul_left _ ((Nat.le_of_dvd hpos hrad).trans ?_)
  have hnat : bad A M e = ((2*A.D*M : ℕ) : 𝓞 K) * ∏ i, e i := by simp [bad]
  rw [hnat,← Ideal.span_singleton_mul_span_singleton,map_mul,Ideal.absNorm_span_natCast,
    RingOfIntegers.rank,Ideal.absNorm_span_singleton,map_prod]
  let absN : ℤ →* ℕ := ⟨⟨Int.natAbs,rfl⟩,Int.natAbs_mul⟩
  rw [show (∏ i, Algebra.norm ℤ (e i)).natAbs = ∏ i, (Algebra.norm ℤ (e i)).natAbs
    from map_prod absN _ _]
  refine Nat.mul_le_mul_left _ ?_
  calc
    _ ≤ ∏ _i : Fin k, (2*(8*A.H)^k)^(finrank ℚ K * k) := by
      refine Finset.prod_le_prod fun i _ => (hn i).trans ?_
      exact Nat.pow_le_pow_right (by have := A.Htwo; positivity)
        (Nat.mul_le_mul_left _ ((Nat.totient_le _).trans (a i).hi))
    _ = _ := by rw [prod_const,card_univ,Fintype.card_fin,← pow_mul,Nat.mul_assoc,sq k]

theorem log_full [NeZero M] [Algebra K ℂ] {a : Fin k → Block k} (hI : I ≠ ⊥)
    (he : ∀ i, Exclusion A (a i) (e i)) :
    Real.log ((discr K).natAbs * ((full I A M e).absNorm:ℝ)) ≤ logBudget I A M k := by
  have hδ := Int.natAbs_pos.mpr (discr_ne_zero K)
  have hi := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hI)
  have hfull := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp
    (full_ne_bot (M := M) hI A fun i => (he i).1))
  have h := full_norm (I := I) (M := M) (a := a) (fun i => (he i).1) (fun i => (he i).normBound)
  refine (Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left
    (Nat.cast_le (α := ℝ) |>.mpr h) (Nat.cast_nonneg _))).trans_eq ?_
  have hd := A.Dpos
  have hh := A.Htwo
  have hm := NeZero.pos M
  rw [logBudget]
  push_cast
  repeat rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  repeat rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  rw [Real.log_mul (by positivity) (by positivity)]
  push_cast
  ring

end TorsionFields.Ground
