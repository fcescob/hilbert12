import Universal.Survey
import Universal.Prime.Comparison
import Universal.Prime.PrimeHigher
import Universal.Prime.LaplacePrime

/-! Passing from the zeta estimate to an actual finite prime test over the
base field, with the original per-tuple bound (not a compositum bound). -/
noncomputable section
namespace TorsionFields.PrimeEstimate
open NumberField Module Hilbert12 Ground
open scoped Classical TorsionFields.Ray

variable {K : Type} [Field K] [NumberField K]

lemma compares_of_estimate (h : Estimate K) : Compares K := by
  refine ⟨h,fun B hB => ?_⟩
  have hb : 1 ≤ B := by linarith
  exact ⟨primeSum_eq_tsum_perPlace K hb, high_le K hb,
    fun hd => high_eq_zero_of_finrank_eq_one hd B⟩

variable [Algebra K ℂ] {x : K} {k M : ℕ} [NeZero M]

omit [Algebra K ℂ] in
lemma budget_lower (A : Budget.Data x) (m : Modulus K) (k : ℕ) (h4 : 4 ∣ M) :
    4.8 * (finrank ℚ K : ℝ) ≤ logBudget m.finite A M k - logDisc K := by
  have hD : (1:ℝ) ≤ A.D := by exact_mod_cast A.Dpos
  have hH : (2:ℝ) ≤ A.H := by exact_mod_cast A.Htwo
  have hM : (4:ℝ) ≤ M := by exact_mod_cast Nat.le_of_dvd (NeZero.pos M) h4
  have hd := Real.log_le_log (by norm_num : (0:ℝ)<2) (show (2:ℝ) ≤ 2*A.D by linarith)
  have hm := Real.log_le_log (by norm_num : (0:ℝ)<2^2) (show (2:ℝ)^2 ≤ M by linarith)
  rw [Real.log_pow,Nat.cast_ofNat] at hm
  have hh := Real.log_nonneg (show (1:ℝ) ≤ 2*(8*(A.H:ℝ))^k by
    exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by linarith)))
  have h : (4.8:ℝ) ≤ Real.log (2 * (A.D:ℝ)) + 3 * Real.log (M:ℝ) +
      (k:ℝ)^2 * Real.log (2 * (8*(A.H:ℝ))^k) := by
    linarith only [Real.log_two_gt_d9,hd,hm,mul_nonneg (sq_nonneg (k:ℝ)) hh]
  rw [logBudget,log_product]
  linarith only [log_norm_nonnegative m,mul_le_mul_of_nonneg_left h
    (Nat.cast_nonneg (finrank ℚ K))]

variable (h : ∀ F : Type, ∀ [Field F] [NumberField F], Estimate F)
include h

theorem generators {A : Budget.Data x} {m b : Modulus K} {a : Fin k → Block k}
    {e : Fin k → 𝓞 K} (h4 : 4 ∣ M) (hb : b.finite = full m.finite A M e)
    (he : ∀ i, Exclusion A (a i) (e i)) :
    ∃ S : Finset (PrimeTo b),
      (∀ P ∈ S, P.val.IsPrime ∧ P.val.absNorm.Prime ∧ (P.val.absNorm : ℝ) ≤ primeBound m.finite A M k) ∧
      Subgroup.closure (idealClass b '' (S : Set (PrimeTo b))) = ⊤ := by
  let r := primeBound m.finite A M k
  let S := {P : PrimeTo b | P.val.IsPrime ∧ P.val.absNorm.Prime ∧ (P.val.absNorm:ℝ) ≤ r}
  have hf : S.Finite := by
    refine (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) ⌊r⌋₊).preimage
      (show Function.Injective (fun P : PrimeTo b => P.val) from Subtype.val_injective).injOn |>.subset ?_
    exact fun P hP => Nat.le_floor hP.2.2
  refine ⟨hf.toFinset,fun P hp => hf.mem_toFinset.mp hp,?_⟩
  let H := Subgroup.closure (idealClass b '' (hf.toFinset : Set _))
  have hfull := log_full (M := M) m.finite_ne_bot he
  rw [← hb,log_product] at hfull
  let _ : NumberField (quotientField b H) := quotientNumberField b H
  apply not_all_split b H (budget_lower A m k h4) (by linarith only [hfull])
    (B := 5 * logBudget m.finite A M k + 2 * finrank ℚ K + 5) (by ring)
    (compares_of_estimate (h K)) (compares_of_estimate (h (quotientField b H)))
  intro P hp hn hz
  exact Subgroup.subset_closure ⟨P,hf.mem_toFinset.mpr ⟨hp,hn,hz⟩,rfl⟩

theorem plan_of_estimate (hx : ‖algebraMap K ℂ x‖ < 1) (A : Budget.Data x) (m : Modulus K)
    (n : ℕ) [NeZero n] : ∃ p : Plan A m n, Short p := by
  have t (k : ℕ) (a : Fin k → Block k) : ∃ s : Survey A m (modulus n a) a,
      ∀ P ∈ s.primes, P.val.absNorm.Prime ∧
        (P.val.absNorm:ℝ) ≤ primeBound m.finite A (modulus n a) k := by
    choose e he _ using fun i => exists_exclusion hx A (a i)
    let b : Modulus K := ⟨full m.finite A (modulus n a) e,
      full_ne_bot m.finite_ne_bot A (fun i => (he i).1),Finset.univ⟩
    obtain ⟨S,hS,hg⟩ := generators h (b := b) (m := m) (four_dvd n a) rfl he
    exact ⟨⟨e,he,b,rfl,rfl,S,fun P hP => (hS P hP).1,hg⟩,fun P hP => (hS P hP).2⟩
  choose s hs using t
  exact ⟨fun k _ a => s k a,fun k _ a => hs k a⟩

end TorsionFields.PrimeEstimate
