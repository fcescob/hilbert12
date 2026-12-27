import Universal.Forms
import TwistedTorsion

noncomputable section
open Finset Complex
open scoped Classical
namespace TorsionFields

/-- The possible degrees of the ordinary product `∏ j, (1 - q ^ j)`. -/
def Wfreq (k : ℕ) := range (k * (k - 1) / 2 + 1)

def Wcoeff (k a : ℕ) : ℤ :=
  ∑ s ∈ (Ico 1 k).powerset with ∑ j ∈ s, j = a, (-1 : ℤ) ^ s.card

/-- Diagonal part of the Laurent expansion, independent of the order of the root. -/
def Wct (k : ℕ) : ℕ := ∑ a ∈ Wfreq k, (Wcoeff k a).natAbs ^ 2

variable {k a b : ℕ}

private lemma Wfreq_mem {s : Finset ℕ} (hs : s ∈ (Ico 1 k).powerset) :
    ∑ j ∈ s, j ∈ Wfreq k := by
  apply mem_range.mpr
  apply Nat.lt_succ_of_le
  rw [← sum_range_id]
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Nat.zero_le _)
  exact fun j hj => mem_range.mpr (mem_Ico.mp (mem_powerset.mp hs hj)).2

lemma Wfreq_bound (ha : a ∈ Wfreq k) (hb : b ∈ Wfreq k) :
    ((a : ℤ) - b).natAbs ≤ k * (k - 1) / 2 := by
  have ha' := mem_range.mp ha
  have hb' := mem_range.mp hb
  omega

lemma Wcoeff_zero (k : ℕ) : Wcoeff k 0 = 1 := by
  have he : {s ∈ (Ico 1 k).powerset | ∑ j ∈ s, j = 0} = {∅} := by
    ext s
    rw [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hs, hz⟩
      apply eq_empty_iff_forall_notMem.mpr
      intro j hj
      have h := (mem_Ico.mp (mem_powerset.mp hs hj)).1
      have : j = 0 := sum_eq_zero_iff.mp hz j hj
      omega
    · rintro rfl
      simp
  rw [Wcoeff, he]
  simp

theorem Wct_pos (k : ℕ) : 0 < Wct k := by
  apply lt_of_lt_of_le _ (single_le_sum (f := fun a => (Wcoeff k a).natAbs ^ 2)
    (fun _ _ => Nat.zero_le _) (show 0 ∈ Wfreq k by simp [Wfreq]))
  simp [Wcoeff_zero]

lemma Wcoeff_l1 (k : ℕ) : ∑ a ∈ Wfreq k, (Wcoeff k a).natAbs ≤ 2 ^ (k - 1) := by
  calc
    _ ≤ ∑ a ∈ Wfreq k, ∑ s ∈ (Ico 1 k).powerset with ∑ j ∈ s, j = a,
        ((-1 : ℤ) ^ s.card).natAbs := sum_le_sum fun _ _ => Int.natAbs_sum_le _ _
    _ = ∑ s ∈ (Ico 1 k).powerset, ((-1 : ℤ) ^ s.card).natAbs :=
      sum_fiberwise_of_maps_to (g := fun s => ∑ j ∈ s, j) (fun _ h => Wfreq_mem h) _
    _ = _ := by simp [Int.natAbs_pow, card_powerset]

theorem Wct_le (k : ℕ) : Wct k ≤ 4 ^ (k - 1) := by
  calc
    _ ≤ (∑ a ∈ Wfreq k, (Wcoeff k a).natAbs) ^ 2 :=
      sum_sq_le_sq_sum_of_nonneg (fun _ _ => Nat.zero_le _)
    _ ≤ (2 ^ (k - 1)) ^ 2 := Nat.pow_le_pow_left (Wcoeff_l1 k) _
    _ = _ := by rw [← pow_mul, mul_comm, pow_mul]; rfl

private lemma Wcoeff_prod (q : ℂ) (k : ℕ) :
    ∏ j ∈ Ico 1 k, (1 - q ^ j) = ∑ a ∈ Wfreq k, (Wcoeff k a : ℂ) * q ^ a := by
  simp only [sub_eq_add_neg, prod_one_add, prod_neg,
    prod_pow_eq_pow_sum _ (fun j => j) q]
  rw [← sum_fiberwise_of_maps_to (g := fun s => ∑ j ∈ s, j)
    (fun _ h => Wfreq_mem (k := k) h)]
  refine sum_congr rfl fun a _ => ?_
  simp only [Wcoeff, Int.cast_sum, Int.cast_pow, Int.cast_neg, Int.cast_one, sum_mul]
  refine sum_congr rfl fun s hs => ?_
  rw [(mem_filter.mp hs).2]

theorem W_spectrum {q : ℂ} (hq : q ≠ 0) (k : ℕ) :
    W q k = ∑ a ∈ Wfreq k, ∑ b ∈ Wfreq k,
      (Wcoeff k a : ℂ) * Wcoeff k b * q ^ ((a : ℤ) - b) := by
  simp only [W, prod_mul_distrib, ← inv_pow, Wcoeff_prod, sum_mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [zpow_sub₀ hq, zpow_natCast, zpow_natCast, div_eq_mul_inv, inv_pow]
  ring

theorem Wct_spectrum (k : ℕ) :
    (Wct k : ℂ) = ∑ a ∈ Wfreq k, ∑ b ∈ Wfreq k,
      (Wcoeff k a : ℂ) * Wcoeff k b * (if a = b then 1 else 0) := by
  rw [Wct, Nat.cast_sum]
  refine sum_congr rfl fun a ha => ?_
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq, ite_eq_left ha]
  rw [Nat.cast_pow, ← sq, ← Int.cast_natCast, Int.natCast_natAbs, ← Int.cast_pow,
    sq_abs, Int.cast_pow]

theorem W_spectrum_l1 (k : ℕ) :
    ∑ a ∈ Wfreq k, ∑ b ∈ Wfreq k, ‖(Wcoeff k a : ℂ) * Wcoeff k b‖ ≤ 4 ^ (k - 1) := by
  have h (a : ℕ) : ‖(Wcoeff k a : ℂ)‖ = ((Wcoeff k a).natAbs : ℝ) := by
    rw [Complex.norm_intCast, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  simp only [norm_mul, h, ← sum_mul_sum, ← sq]
  have hb : (∑ a ∈ Wfreq k, (Wcoeff k a).natAbs) ^ 2 ≤ 4 ^ (k - 1) := by
    apply (Nat.pow_le_pow_left (Wcoeff_l1 k) 2).trans
    rw [← pow_mul, mul_comm, pow_mul]
    exact le_rfl
  exact_mod_cast hb

variable {R : Type*} [Group R] [Fintype R] {n D : ℕ}

private lemma mean_quotient {H : Type*} [Group H] [Fintype H] (π : R →* H)
    (hπ : Function.Surjective π) (f : H → ℂ) :
    (∑ g, f (π g)) / (Fintype.card R : ℂ) = (∑ a, f a) / (Fintype.card H : ℂ) := by
  have hr : (Fintype.card R : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hh : (Fintype.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply (div_eq_div_iff hr hh).mpr
  calc
    _ = ∑ _ : H, ∑ g, f (π g) := by simp [mul_comm]
    _ = ∑ a : H, ∑ g, f (a * π g) := by
      refine sum_congr rfl fun a _ => ?_
      obtain ⟨b, rfl⟩ := hπ a
      symm
      exact Fintype.sum_equiv (Equiv.mulLeft b) _ _ fun g => by rw [← map_mul]; rfl
    _ = ∑ _ : R, ∑ a, f a := by
      rw [sum_comm]
      refine sum_congr rfl fun g _ => ?_
      exact Fintype.sum_equiv (Equiv.mulRight (π g)) _ _ fun _ => rfl
    _ = _ := by simp [mul_comm]

/-- A twisted average on a quotient either vanishes or descends with its
normalization unchanged. No commutativity is required of the source. -/
private lemma twisted_mean_quotient (c : R →* (ZMod n)ˣ) (ν : R →* ℂ)
    (f : (ZMod n)ˣ → ℂ) :
    (∑ g, ν g * f (c g)) = 0 ∨ ∃ χ : c.range →* ℂ,
      (∑ g, ν g * f (c g)) / (Fintype.card R : ℂ) =
      (∑ a : c.range, χ a * f a) / (Fintype.card c.range : ℂ) := by
  by_cases hk : c.ker ≤ ν.ker
  · right
    let e := QuotientGroup.quotientKerEquivRange c
    let χ := (QuotientGroup.lift c.ker ν hk).comp e.symm.toMonoidHom
    have he (g : R) : χ (c.rangeRestrict g) = ν g := by
      change QuotientGroup.lift c.ker ν hk (e.symm (e (QuotientGroup.mk g))) = ν g
      rw [e.symm_apply_apply]
      rfl
    refine ⟨χ, ?_⟩
    simpa only [he] using! mean_quotient c.rangeRestrict c.rangeRestrict_surjective
      (fun a => χ a * f a)
  · left
    obtain ⟨a, ha, hν⟩ : ∃ a : R, c a = 1 ∧ ν a ≠ 1 := by
      by_contra! h
      exact hk (fun g hg => h g hg)
    have ht : ν a * (∑ g, ν g * f (c g)) = 1 * (∑ g, ν g * f (c g)) := by
      rw [one_mul, mul_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft a) _ _ fun g => ?_
      change ν a * (ν g * f (c g)) = ν (a * g) * f (c (a * g))
      rw [map_mul, map_mul, ha, one_mul, mul_assoc]
    exact (mul_eq_mul_right_iff.mp ht).resolve_left hν

variable [NeZero n]

theorem principal_pow_stdAddChar (x : ZMod n) :
    principal n ^ x.val = ZMod.stdAddChar x := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply, principal,
    Hilbert12.TorsionSeparation.principal, ← Complex.exp_nat_mul]
  congr 1
  ring

open Hilbert12.TwistedTorsion

private lemma mixed_gauss_nat (c : R →* (ZMod n)ˣ) (hc : c.range.index ≤ D)
    (u : (ZMod n)ˣ) (ν : R →* ℂ) (h : ℕ) :
    ‖(∑ g, ν g * (principal n ^ (c g * u).val.val) ^ h) / (Fintype.card R : ℂ)‖ ≤
      (D : ℝ) * Real.sqrt n / n.totient * Real.sqrt (Nat.gcd n h) := by
  let f (a : (ZMod n)ˣ) := ZMod.stdAddChar (a.val * ((h : ZMod n) * u.val))
  have he (a : (ZMod n)ˣ) : (principal n ^ (a * u).val.val) ^ h = f a := by
    rw [principal_pow_stdAddChar, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, Units.val_mul,
      mul_left_comm]
  simp_rw [he]
  rcases twisted_mean_quotient c ν f with hz | ⟨χ, hχ⟩
  · rw [hz, zero_div, norm_zero]
    positivity
  rw [hχ, norm_div, Complex.norm_natCast]
  have hs := mixed_gauss_sq χ c.range.subtype_injective u h
  have hs' := Real.sqrt_le_sqrt hs
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (Nat.cast_nonneg _)] at hs'
  have hcard : (n.totient : ℝ) = (c.range.index : ℝ) * Fintype.card c.range := by
    have hi := c.range.index_mul_card
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient] at hi
    exact_mod_cast hi.symm
  have ht : (n.totient : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
    (Nat.totient_pos.mpr (NeZero.pos _)).ne'
  have hp : (Fintype.card c.range : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc
    _ ≤ Real.sqrt n * Real.sqrt (Nat.gcd n h) / Fintype.card c.range :=
      div_le_div_of_nonneg_right hs' (Nat.cast_nonneg _)
    _ = (c.range.index : ℝ) * Real.sqrt n / n.totient * Real.sqrt (Nat.gcd n h) := by
      rw [div_mul_eq_mul_div, div_eq_div_iff hp ht, hcard]
      ring
    _ ≤ _ := by gcongr

/-- Uniform mixed Fourier bound for any integer frequency and any primitive
argument. The image of `c` may be proper, and `c` may have a kernel. -/
theorem mixed_gauss_gcd (c : R →* (ZMod n)ˣ) (hc : c.range.index ≤ D)
    (u : (ZMod n)ˣ) (ν : R →* ℂ) (h : ℤ) :
    ‖(∑ g, ν g * (principal n ^ (c g * u).val.val) ^ h) / (Fintype.card R : ℂ)‖ ≤
      (D : ℝ) * Real.sqrt n / n.totient * Real.sqrt (Nat.gcd n h.natAbs) := by
  rcases lt_or_ge h 0 with hm | hm
  · have he (a : (ZMod n)ˣ) :
        (principal n ^ (a * u).val.val) ^ h =
        (principal n ^ (a * -u).val.val) ^ h.natAbs := by
      rw [principal_pow_stdAddChar, principal_pow_stdAddChar, Units.val_mul,
        Units.val_mul, Units.val_neg, mul_neg, AddChar.map_neg_eq_inv, inv_pow,
        ← zpow_natCast, ← zpow_neg, Int.natCast_natAbs, abs_of_neg hm, neg_neg]
    simp_rw [he]
    exact mixed_gauss_nat c hc (-u) ν _
  · simpa only [← zpow_natCast, Int.natCast_natAbs, abs_of_nonneg hm] using
      mixed_gauss_nat c hc u ν h.natAbs

theorem mixed_gauss (c : R →* (ZMod n)ˣ) (hc : c.range.index ≤ D)
    (u : (ZMod n)ˣ) (ν : R →* ℂ) (h : ℤ) (hh : h ≠ 0) :
    ‖(∑ g, ν g * (principal n ^ (c g * u).val.val) ^ h) / (Fintype.card R : ℂ)‖ ≤
      (D : ℝ) * Real.sqrt n / n.totient * Real.sqrt h.natAbs := by
  refine (mixed_gauss_gcd c hc u ν h).trans ?_
  gcongr
  exact Nat.le_of_dvd (Int.natAbs_pos.mpr hh) (Nat.gcd_dvd_right ..)

theorem mixed_gauss_linear (c : R →* (ZMod n)ˣ) (hc : c.range.index ≤ D)
    (u : (ZMod n)ˣ) (ν : R →* ℂ) :
    ‖(∑ g, ν g * principal n ^ (c g * u).val.val) / (Fintype.card R : ℂ)‖ ≤
      (D : ℝ) * Real.sqrt n / n.totient := by
  simpa using mixed_gauss_nat c hc u ν 1

theorem Wct_real_bounds (k : ℕ) : 1 ≤ (Wct k : ℝ) ∧ (Wct k : ℝ) ≤ 4 ^ (k - 1) := by
  constructor
  · exact_mod_cast Nat.succ_le_of_lt (Wct_pos k)
  · exact_mod_cast Wct_le k

theorem mixed_mean_character (ν : R →* ℂ) :
    (∑ g, ν g) / (Fintype.card R : ℂ) = if ν = 1 then 1 else 0 := by
  by_cases hv : ν = 1
  · subst ν
    simp [Fintype.card_ne_zero]
  obtain ⟨a, ha⟩ : ∃ a : R, ν a ≠ 1 := by
    by_contra! h
    exact hv (MonoidHom.ext h)
  have he : ν a * (∑ g, ν g) = 1 * (∑ g, ν g) := by
    rw [one_mul, mul_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft a) _ _ fun g => (map_mul ν a g).symm
  rw [(mul_eq_mul_right_iff.mp he).resolve_left ha, zero_div, ite_eq_right hv]

private lemma Wfreq_sqrt_le (ha : a ∈ Wfreq k) (hb : b ∈ Wfreq k) :
    Real.sqrt ((a : ℤ) - b).natAbs ≤ k := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨Nat.cast_nonneg _, ?_⟩
  have he : ((a : ℤ) - b).natAbs ≤ k ^ 2 := by
    rw [sq]
    exact (Wfreq_bound ha hb).trans ((Nat.div_le_self _ _).trans
      (Nat.mul_le_mul_left k (Nat.sub_le _ _)))
  exact_mod_cast he

/-- The moving argument costs a uniform `sqrt n / φ(n)` factor for each level,
including levels above `n` where the product itself vanishes. -/
theorem mixed_W (c : R →* (ZMod n)ˣ) (hc : c.range.index ≤ D)
    (u : (ZMod n)ˣ) (ν : R →* ℂ) (k : ℕ) :
    ‖(∑ g, ν g * W (principal n ^ (c g * u).val.val) k) / (Fintype.card R : ℂ) -
        (if ν = 1 then (Wct k : ℂ) else 0)‖ ≤
      (D : ℝ) * Real.sqrt n / n.totient * k * 4 ^ (k - 1) := by
  let q (g : R) := principal n ^ (c g * u).val.val
  let A (a b : ℕ) : ℂ := (Wcoeff k a : ℂ) * Wcoeff k b
  let M (a b : ℕ) :=
    (∑ g, ν g * q g ^ ((a : ℤ) - b)) / (Fintype.card R : ℂ)
  let m (a b : ℕ) : ℂ := if a = b then (if ν = 1 then 1 else 0) else 0
  let E := (D : ℝ) * Real.sqrt n / n.totient * k
  have hq (g : R) : q g ≠ 0 :=
    pow_ne_zero _ ((principal_primitive n).ne_zero (NeZero.ne _))
  have hW : (∑ g, ν g * W (q g) k) / (Fintype.card R : ℂ) =
      ∑ a ∈ Wfreq k, ∑ b ∈ Wfreq k, A a b * M a b := by
    have hf (g : R) := W_spectrum (hq g) k
    simp_rw [hf, mul_sum]
    rw [sum_comm, sum_div]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm, sum_div]
    refine sum_congr rfl fun b _ => ?_
    dsimp only [A, M]
    rw [← mul_div_assoc, mul_sum]
    congr 1
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have hct : (if ν = 1 then (Wct k : ℂ) else 0) =
      ∑ a ∈ Wfreq k, ∑ b ∈ Wfreq k, A a b * m a b := by
    by_cases h : ν = 1
    · simpa only [m, A, ite_eq_left h] using Wct_spectrum k
    · simp [m, h]
  have hm (a) (ha : a ∈ Wfreq k) (b) (hb : b ∈ Wfreq k) : ‖M a b - m a b‖ ≤ E := by
    by_cases hab : a = b
    · subst b
      simp only [M, m, sub_self, zpow_zero, mul_one, mixed_mean_character,
        ite_eq_left (rfl : a = a), norm_zero]
      dsimp only [E]
      positivity
    · simp only [m, ite_eq_right hab, sub_zero]
      have hne : (a : ℤ) - b ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hab)
      exact (mixed_gauss c hc u ν _ hne).trans
        (mul_le_mul_of_nonneg_left (Wfreq_sqrt_le ha hb) (by positivity))
  change ‖(∑ g, ν g * W (q g) k) / (Fintype.card R : ℂ) - _‖ ≤ E * _
  rw [hW, hct, ← sum_sub_distrib]
  calc
    _ ≤ ∑ a ∈ Wfreq k, ∑ b ∈ Wfreq k, ‖A a b‖ * E := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun a ha => ?_)
      rw [← sum_sub_distrib]
      refine (norm_sum_le _ _).trans (sum_le_sum fun b hb => ?_)
      rw [← mul_sub, norm_mul]
      exact mul_le_mul_of_nonneg_left (hm a ha b hb) (norm_nonneg _)
    _ = E * (∑ a ∈ Wfreq k, ∑ b ∈ Wfreq k, ‖A a b‖) := by
      simp only [← sum_mul]
      rw [mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (W_spectrum_l1 k) (by dsimp only [E]; positivity)

end TorsionFields
