import Research.Combined.CMBase

noncomputable section
namespace TorsionFields.Combined
open Hilbert12 Hilbert12.CM
open scoped NumberField nonZeroDivisors

variable {K : Type} [Field K] [NumberField K] {I J : Fractional K} {P : Ideal (𝓞 K)}

private lemma primeMaximal (hp : P.absNorm.Prime) : P.IsMaximal :=
  (Ideal.isPrime_of_irreducible_absNorm ((Nat.irreducible_iff_nat_prime _).mpr hp)).isMaximal
    (mt Ideal.absNorm_eq_zero_iff.mpr hp.ne_zero)

omit [NumberField K] in
private lemma primeInclusion (he : (P : Fractional K) * J = I) : I ≤ J := by
  rw [← he]
  exact (mul_left_mono FractionalIdeal.coeIdeal_le_one).trans_eq (one_mul J)

/-- Dividing any intermediate fractional ideal by `J` gives an integral ideal
between `P` and the unit ideal. -/
private lemma primeSpan (hP : P.IsMaximal) (he : (P : Fractional K) * J = I)
    {x : K} (hx : x ∈ J) (hx' : x ∉ I) :
    I + FractionalIdeal.spanSingleton (𝓞 K)⁰ x = J := by
  have hJ : J ≠ 0 := by
    intro h
    apply hx'
    rwa [← he, h, mul_zero, ← h]
  let A := I + FractionalIdeal.spanSingleton (𝓞 K)⁰ x
  have hAJ : A ≤ J := sup_le (primeInclusion he) (FractionalIdeal.spanSingleton_le_iff_mem.mpr hx)
  have hdiv : A / J ≤ 1 := by
    rw [div_eq_mul_inv]
    exact (mul_left_mono hAJ).trans_eq (mul_inv_cancel₀ hJ)
  obtain ⟨Q, hQ⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp hdiv
  have hQJ : (Q : Fractional K) * J = A := by rw [hQ, div_mul_cancel₀ _ hJ]
  have hPQ : P ≤ Q := by
    rw [← FractionalIdeal.coeIdeal_le_coeIdeal K, hQ, FractionalIdeal.le_div_iff_mul_le hJ, he]
    exact le_sup_left
  have hne : P ≠ Q := by
    intro h
    apply hx'
    rw [← he, h, hQJ]
    exact FractionalIdeal.spanSingleton_le_iff_mem.mp le_sup_right
  rw [hP.out.2 Q (lt_of_le_of_ne hPQ hne), FractionalIdeal.coeIdeal_top, one_mul] at hQJ
  exact hQJ.symm

private lemma primeResidue [NeZero P.absNorm] (hp : P.absNorm.Prime) (a : 𝓞 K) :
    ∃! i : Fin P.absNorm, a - (i.val : 𝓞 K) ∈ P := by
  let : Finite (𝓞 K ⧸ P) := (Ideal.absNorm_ne_zero_iff P).mp hp.ne_zero
  let := Fintype.ofFinite (𝓞 K ⧸ P)
  have hcard : Fintype.card (𝓞 K ⧸ P) = P.absNorm := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  let e := (ZMod.ringEquivOfPrime (𝓞 K ⧸ P) hp hcard).symm
  let u := e (Ideal.Quotient.mk P a)
  have he (i : Fin P.absNorm) : a - (i.val : 𝓞 K) ∈ P ↔ u = (i.val : ZMod P.absNorm) := by
    rw [← Ideal.Quotient.eq, ← e.injective.eq_iff, map_natCast, map_natCast]
  refine ⟨⟨u.val, u.val_lt⟩, (he _).mpr (ZMod.natCast_zmod_val u).symm, ?_⟩
  intro i hi
  apply Fin.ext
  exact (ZMod.val_natCast_of_lt i.isLt).symm.trans (congrArg ZMod.val ((he i).mp hi).symm)

/-- The annihilator of a nonzero class modulo `I` contains `P` and is proper,
so prime norm gives a unique integer digit for each scalar acting on the class. -/
private lemma primeDigit [NeZero P.absNorm] (hp : P.absNorm.Prime)
    (he : (P : Fractional K) * J = I) {x : K} (hx : x ∈ J) (hx' : x ∉ I) (a : 𝓞 K) :
    ∃! i : Fin P.absNorm, a • x - (i.val : K) * x ∈ I := by
  have hann : P = (I : Submodule (𝓞 K) K).colon {x} := by
    apply (primeMaximal hp).eq_of_le
    · rw [Ne, Submodule.colon_eq_top_iff_subset, Set.singleton_subset_iff]
      exact hx'
    · intro b hb
      rw [Submodule.mem_colon_singleton, Algebra.smul_def]
      change algebraMap (𝓞 K) K b * x ∈ I
      rw [← he]
      exact FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_coeIdeal_of_mem _ hb) hx
  have hd (n : ℕ) : a - (n : 𝓞 K) ∈ P ↔ a • x - (n : K) * x ∈ I := by
    rw [hann, Submodule.mem_colon_singleton, sub_smul, Algebra.smul_def (n : 𝓞 K), map_natCast]
    rfl
  simp_rw [← hd]
  exact primeResidue hp a

private lemma primeProduct (hP : P ≠ ⊥) :
    (P : Fractional K) * (I / (P : Fractional K)) = I :=
  mul_div_cancel₀ _ (FractionalIdeal.coeIdeal_ne_zero.mpr hP)

variable [Algebra K ℂ] {L M : PeriodPair} {s : ℂ}

private lemma primeScaledMem (hs : s ≠ 0) (hL : IdealPeriods I s L) (x : K) :
    s * algebraMap K ℂ x ∈ L.lattice ↔ x ∈ I := by
  change s * algebraMap K ℂ x ∈ (L.lattice : Set ℂ) ↔ x ∈ I
  rw [hL]
  constructor
  · rintro ⟨y, hy, h⟩
    exact (algebraMap K ℂ).injective (mul_left_cancel₀ hs h) ▸ hy
  · exact fun hx => ⟨x, hx, rfl⟩

private lemma primeFamily [NeZero P.absNorm] (hp : P.absNorm.Prime) (hs : s ≠ 0)
    (hL : IdealPeriods I s L) (hM : IdealPeriods J s M) (he : (P : Fractional K) * J = I)
    {x : K} (hx : x ∈ J) (hx' : x ∉ I) :
    Reps L M (fun i : Fin P.absNorm => s * algebraMap K ℂ ((i.val : K) * x)) := by
  constructor
  · intro y hy
    change y ∈ (L.lattice : Set ℂ) at hy
    change y ∈ (M.lattice : Set ℂ)
    rw [hL] at hy
    rw [hM]
    exact Set.image_mono (show (I : Set K) ⊆ (J : Set K) from primeInclusion he) hy
  · simp
  · intro i
    apply (primeScaledMem hs hM _).mpr
    rw [← nsmul_eq_mul]
    exact (J : Submodule (𝓞 K) K).nsmul_mem hx i.val
  · intro i j hij
    rw [← mul_sub, ← map_sub, primeScaledMem hs hL] at hij
    apply (primeDigit hp he hx hx' (i.val : 𝓞 K)).unique
    · rw [Algebra.smul_def, map_natCast, sub_self]
      exact I.zero_mem
    · rwa [Algebra.smul_def, map_natCast]
  · intro y hy
    change y ∈ (M.lattice : Set ℂ) at hy
    rw [hM] at hy
    obtain ⟨b, hb, rfl⟩ := hy
    change b ∈ J at hb
    rw [← primeSpan (primeMaximal hp) he hx hx', FractionalIdeal.mem_add] at hb
    obtain ⟨c, hc, d, hd, rfl⟩ := hb
    obtain ⟨a, rfl⟩ := (FractionalIdeal.mem_spanSingleton _).mp hd
    obtain ⟨i, hi, -⟩ := primeDigit hp he hx hx' a
    refine ⟨i, ?_⟩
    rw [← mul_sub, ← map_sub, primeScaledMem hs hL, add_sub_assoc]
    exact (I : Submodule (𝓞 K) K).add_mem hc hi

/-- The larger lattice has prime index over the smaller one. -/
theorem prime_reps [NeZero P.absNorm] (hI : I ≠ 0) (hs : s ≠ 0) (hp : P.absNorm.Prime)
    (hL : IdealPeriods I s L) (hM : IdealPeriods (I / (P : Fractional K)) s M) :
    ∃ t : Fin P.absNorm → ℂ, Reps L M t := by
  have he := primeProduct (I := I) (P := P) (mt Ideal.absNorm_eq_zero_iff.mpr hp.ne_zero)
  have hstrict : ∃ x ∈ I / (P : Fractional K), x ∉ I := by
    by_contra! h
    have hEq := le_antisymm (primeInclusion he) (fun x hx => h x hx)
    rw [← hEq] at he
    have h1 := mul_right_cancel₀ hI (he.trans (one_mul I).symm)
    exact (primeMaximal hp).ne_top ((FractionalIdeal.coeIdeal_eq_one.mp h1).trans Ideal.one_eq_top)
  obtain ⟨x, hx, hx'⟩ := hstrict
  exact ⟨_, primeFamily hp hs hL hM he hx hx'⟩

/-- Every nonzero class generates all nonzero classes by positive multiples below the norm. -/
theorem prime_reps_multiples (hs : s ≠ 0) (hp : P.absNorm.Prime)
    (hL : IdealPeriods I s L) (hM : IdealPeriods (I / (P : Fractional K)) s M)
    {z w : ℂ} (hz : z ∈ M.lattice) (hz' : z ∉ L.lattice)
    (hw : w ∈ M.lattice) (hw' : w ∉ L.lattice) :
    ∃ n : ℕ, 0 < n ∧ n < P.absNorm ∧ w - (n : ℂ) * z ∈ L.lattice := by
  let : NeZero P.absNorm := ⟨hp.ne_zero⟩
  change z ∈ (M.lattice : Set ℂ) at hz
  rw [hM] at hz
  obtain ⟨x, hx, rfl⟩ := hz
  have hx' := mt (primeScaledMem hs hL x).mpr hz'
  have he := primeProduct (I := I) (P := P) (mt Ideal.absNorm_eq_zero_iff.mpr hp.ne_zero)
  obtain ⟨i, hi⟩ := (primeFamily hp hs hL hM he hx hx').cover w hw
  rw [map_mul, map_natCast, mul_left_comm s] at hi
  refine ⟨i.val, Nat.pos_of_ne_zero ?_, i.isLt, hi⟩
  intro h
  exact hw' (by simpa only [h, Nat.cast_zero, zero_mul, sub_zero] using hi)

/-- The norm annihilates the lattice quotient, even without primality. -/
theorem prime_killed (hP : P ≠ ⊥) (hL : IdealPeriods I s L)
    (hM : IdealPeriods (I / (P : Fractional K)) s M) {w : ℂ} (hw : w ∈ M.lattice) :
    (P.absNorm : ℂ) * w ∈ L.lattice := by
  change w ∈ (M.lattice : Set ℂ) at hw
  rw [hM] at hw
  obtain ⟨x, hx, rfl⟩ := hw
  change _ ∈ (L.lattice : Set ℂ)
  rw [hL]
  refine ⟨(P.absNorm : K) * x, ?_, by simp only [map_mul, map_natCast, mul_left_comm s]⟩
  change (P.absNorm : K) * x ∈ I
  rw [← primeProduct (I := I) hP]
  apply FractionalIdeal.mul_mem_mul _ hx
  simpa only [map_natCast] using
    FractionalIdeal.mem_coeIdeal_of_mem (𝓞 K)⁰ (P := K) (Ideal.absNorm_mem P)

end TorsionFields.Combined
