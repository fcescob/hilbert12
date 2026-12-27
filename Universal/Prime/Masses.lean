import Universal.Prime.Basic

noncomputable section
namespace TorsionFields.PrimeEstimate
open NumberField IsDedekindDomain Finset
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {B : ℝ}

def perPlace (B : ℝ) (v : Place K) := ∑' j : ℕ,
  Real.log v.asIdeal.absNorm * weight B (v.asIdeal.absNorm ^ (j+1))

def selected (B : ℝ) (P : Place K → Prop) := ∑' v, if P v then perPlace B v else 0

def high (K : Type) [Field K] [NumberField K] (B : ℝ) :=
  selected B (fun v : Place K => ¬ v.asIdeal.absNorm.Prime)

def excluded (B : ℝ) (I : Ideal (𝓞 K)) := selected B (fun v : Place K => I ≤ v.asIdeal)

def ordinary (B : ℝ) (I : Ideal (𝓞 K)) :=
  selected B (fun v : Place K => v.asIdeal.absNorm.Prime ∧ ¬ I ≤ v.asIdeal)

lemma norm_gt (v : Place K) : 1 < v.asIdeal.absNorm := by
  have h0 := mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot
  have h1 := mt Ideal.absNorm_eq_one_iff.mp v.isPrime.ne_top
  omega

lemma size_gt (i : Index K) : 1 < size i := one_lt_pow₀ (norm_gt i.1) (Nat.succ_ne_zero _)

lemma weight_nonneg (hB : 0 < B) (n : ℕ) : 0 ≤ weight B n := by
  by_cases hn : n = 0
  · simp [hn,weight]
  unfold weight
  have hl := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast Nat.pos_of_ne_zero hn)
  exact mul_nonneg (by positivity) (le_min hl (le_max_right ..))

lemma weight_zero (hB : 0 < B) {n : ℕ} (h : B^2 < n) : weight B n = 0 := by
  have hn : (0:ℝ) < n := (by positivity : 0 < B^2).trans h
  have hu : 2 * Real.log B < Real.log n := by
    simpa only [Real.log_pow,Nat.cast_ofNat] using Real.log_lt_log (by positivity) h
  have hl := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast Nat.cast_pos.mp hn)
  rw [weight,max_eq_right (sub_nonpos.mpr hu.le),min_eq_right hl,mul_zero]

lemma weight_le (hB : 0 < B) (n : ℕ) : weight B n ≤ 3/4 := by
  by_cases hn : n = 0
  · norm_num [hn,weight]
  by_cases h : B^2 < n
  · rw [weight_zero hB h]; norm_num
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have he : Real.log n ≤ 2 * Real.log B := by
    simpa only [Real.log_pow,Nat.cast_ofNat] using Real.log_le_log hn' (not_lt.mp h)
  let t := Real.log B - Real.log n / 2
  have ht : 0 ≤ t := by unfold t; linarith
  have hrt : Real.sqrt n / B = (Real.exp t)⁻¹ := by
    rw [← Real.exp_neg, show -t = Real.log n / 2 - Real.log B by unfold t; ring,
      Real.exp_sub,Real.exp_log hB,← Real.log_sqrt (le_of_lt hn'),Real.exp_log (by positivity)]
  rw [weight,max_eq_left (sub_nonneg.mpr he),hrt]
  refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans ?_
  rw [inv_mul_le_iff₀ (Real.exp_pos _)]
  have ha := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t-1)) (Real.exp_pos 1).le
  rw [← Real.exp_add,show 1+(t-1) = t by ring,sub_add_cancel] at ha
  have hh : (8/3:ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  rw [show 2 * Real.log B - Real.log n = 2*t by unfold t;ring]
  nlinarith [mul_le_mul_of_nonneg_right hh ht]

lemma perPlace_nonneg (hB : 0 < B) (v : Place K) : 0 ≤ perPlace B v :=
  tsum_nonneg fun _ => mul_nonneg (Real.log_nonneg (by exact_mod_cast (norm_gt v).le)) (weight_nonneg hB _)

lemma perPlace_zero (hB : 0 < B) {v : Place K} (hv : B^2 < v.asIdeal.absNorm) : perPlace B v = 0 := by
  unfold perPlace
  refine (tsum_congr (g := fun _ => (0:ℝ)) fun j => ?_).trans tsum_zero
  have h : B^2 < ((v.asIdeal.absNorm ^ (j+1) : ℕ) : ℝ) :=
    hv.trans_le (Nat.cast_le.mpr (Nat.le_self_pow (Nat.succ_ne_zero j) _))
  rw [weight_zero hB h,mul_zero]

lemma finite_places (x : ℝ) : {v : Place K | (v.asIdeal.absNorm:ℝ) ≤ x}.Finite := by
  refine (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) ⌊x⌋₊).preimage
    (show Function.Injective (fun v : Place K => v.asIdeal) from fun _ _ h => by
      dsimp only at h; ext; rw [h]).injOn |>.subset ?_
  exact fun v h => Nat.le_floor h

lemma perPlace_finite (hB : 0 < B) : (Function.support (perPlace (K := K) B)).Finite :=
  (finite_places (B^2)).subset fun _ h => le_of_not_gt fun hv => h (perPlace_zero hB hv)

lemma selected_finite (hB : 0 < B) (P : Place K → Prop) :
    (Function.support fun v => if P v then perPlace B v else 0).Finite := by
  refine (perPlace_finite hB).subset fun v h => ?_
  exact fun he => h (by simp [he])

end TorsionFields.PrimeEstimate
