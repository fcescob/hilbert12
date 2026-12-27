module

public import NormalFourier
public import TorsionSeparation
public import Mathlib.Algebra.Ring.Aut
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! A single evaluation at the principal root separates the cyclotomic
coordinate and every active character, including when several restrict to
the same character over the cyclotomic subfield. -/

@[expose] public noncomputable section
namespace Hilbert12
open Finset TorsionSeparation
open scoped Classical

/-- At the actual factorial scale the principal root cannot be confused with
any other root of the same order, even when the coefficient lists differ. -/
theorem principal_argument {n : ℕ} (hn : 0 < n) {q' : ℂ} (hq' : q' ^ n = 1)
    {b b' : ℕ → ℂ} (hb : Bounded b n) (hb' : Bounded b' n)
    (he : F factorialCoeff n (principal n) b = F factorialCoeff n q' b') :
    principal n = q' := by
  have hp : IsPrimitiveRoot (principal n) n := Complex.isPrimitiveRoot_exp n hn.ne'
  have hq : ‖principal n‖ = 1 := hp.norm'_eq_one hn.ne'
  have hu := Complex.norm_eq_one_of_pow_eq_one hq' hn.ne'
  have ht (z : ℂ) (hz : ‖z‖ = 1) (v : ℕ → ℂ) (hv : Bounded v n) :
      ‖tail factorialCoeff z v 2 n‖ ≤ (1 / 1000 : ℝ) * ‖1 - z‖ := by
    have h := norm_tail_le factorialCoeff_decay hz hv (le_refl 2)
    rw [W_two] at h
    have hz' : ‖1 - z‖ ≤ 2 := by
      simpa [hz, one_add_one_eq_two] using norm_sub_le (1 : ℂ) z
    norm_num [factorialCoeff, Nat.factorial] at h
    nlinarith [norm_nonneg (1 - z)]
  have hg : ‖principal n - q'‖ ≤ 1 / 400 * ‖1 - principal n‖ := by
    have hd : principal n - q' = tail factorialCoeff q' b' 2 n -
        tail factorialCoeff (principal n) b 2 n := by
      apply sub_eq_sub_iff_add_eq_add.mpr
      rw [add_comm (tail factorialCoeff q' b' 2 n)]
      exact add_left_cancel he
    have hs := norm_sub_le (tail factorialCoeff q' b' 2 n)
      (tail factorialCoeff (principal n) b 2 n)
    rw [← hd] at hs
    have htri : ‖1 - q'‖ ≤ ‖1 - principal n‖ + ‖principal n - q'‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le (1 - principal n) (principal n - q')
    linarith only [hs, ht _ hq _ hb, ht _ hu _ hb', htri, norm_nonneg (1 - principal n)]
  have hc : (n : ℝ) * ‖1 - principal n‖ ≤ 8 := by
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi / n)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h
    have ht' : principal n = Complex.exp (Complex.I * (↑(2 * Real.pi / (n : ℝ)) : ℂ)) := by
      unfold principal
      push_cast
      congr 1
      ring
    rw [ht', norm_sub_rev, mul_comm]
    exact ((le_div_iff₀ hn').mp h).trans (by linarith only [Real.pi_le_four])
  by_contra hne
  have hl := root_gap hn hp.pow_eq_one hq' hne
  linarith only [hl, hc, mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg n)]

variable {G E ι : Type*} [CommGroup G] [Fintype G] [Field E] [Fintype ι]

private def fixing (σ : G →* RingAut E) (q : E) : Subgroup G where
  carrier := {g | σ g q = q}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change σ a q = q at ha
    change σ b q = q at hb
    change σ (a * b) q = q
    rw [map_mul, RingAut.mul_apply, hb, ha]
  inv_mem' {a} ha := by
    change σ a q = q at ha
    change σ a⁻¹ q = q
    apply (σ a).injective
    rw [← RingAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, RingAut.one_apply, ha]

/-- Each label `i` is one literal term of the orbit expansion at `level i`.
The conclusion identifies the subgroup fixing the entire evaluation `y`.
Taking fixed fields gives exactly the compositum, not just inclusion. -/
theorem exact_stabilizer (σ : G →* RingAut E) (j : E →+* ℂ)
    {n : ℕ} (hn : 0 < n) (q y : E) (hq : j q = principal n)
    (b : G → ℕ → ℂ) (hb : ∀ g, Bounded (b g) n)
    (hy : ∀ g, j (σ g y) = F factorialCoeff n (j (σ g q)) (b g))
    (level : ι → ℕ) (hl : ∀ i, level i ∈ Ico 2 (n+1))
    (χ : ι → G →* ℂ) (c : ι → ℂ) (hc : ∀ i, 0 < (c i).re + (c i).im)
    (hexp : ∀ g k, k ∈ Ico 2 (n+1) → b g k = ∑ i, if level i = k then c i * χ i g else 0)
    (g : G) : σ g y = y ↔ σ g q = q ∧ ∀ i, χ i g = 1 := by
  have hprim : IsPrimitiveRoot (principal n) n := Complex.isPrimitiveRoot_exp n hn.ne'
  have hroot : q ^ n = 1 := j.injective (by rw [map_pow, hq, hprim.pow_eq_one, map_one])
  have hfix (he : σ g y = y) : σ g q = q := by
    have he' := hy 1
    rw [map_one, RingAut.one_apply, RingAut.one_apply, hq, ← he, hy] at he'
    have hp := principal_argument hn (q' := j (σ g q))
      (by rw [← map_pow, ← map_pow, hroot, map_one, map_one]) (hb 1) (hb g) he'.symm
    exact j.injective (hp.symm.trans hq.symm)
  let H := fixing σ q
  let w (k : ℕ) := factorialCoeff k * W (principal n) k
  let c' (i : ι) := w (level i) • c i
  have hc' (i : ι) : 0 < (c' i).re + (c' i).im := by
    obtain ⟨hlow, hhigh⟩ := mem_Ico.mp (hl i)
    have hw : 0 < w (level i) := mul_pos (factorialCoeff_decay.pos _ hlow)
      (lt_of_le_of_ne (W_nonneg _ _) (W_ne_zero_of_primitive hprim (by omega)).symm)
    simp only [c', Complex.smul_re, Complex.smul_im, smul_eq_mul, ← mul_add]
    exact mul_pos hw (hc i)
  let f (a : H) := j (σ a.val y) - (2 + principal n)
  have hf (a : H) : f a = ∑ i, c' i * ((χ i).comp H.subtype) a := by
    have ha : σ a.val q = q := a.property
    unfold f
    rw [hy, ha, hq, F, ← add_assoc, add_sub_cancel_left]
    unfold tail
    calc
      _ = ∑ k ∈ Ico 2 (n+1), ∑ i, if level i = k then c' i * χ i a.val else 0 := by
        refine sum_congr rfl fun k hk => ?_
        rw [hexp a.val k hk, smul_sum]
        refine sum_congr rfl fun i _ => ?_
        by_cases he : level i = k
        · simp only [he, ite_true, c', w, smul_mul_assoc]
        · simp [he]
      _ = _ := by
        rw [sum_comm]
        simp [hl]
  have hiff (u : H) : σ u.val y = y ↔ ∀ i, χ i u.val = 1 := by
    change σ u.val y = y ↔ ∀ i, ((χ i).comp H.subtype) u = 1
    rw [← stabilizer_expansion hf hc']
    constructor
    · intro he a
      simp only [f, Subgroup.coe_mul, map_mul, RingAut.mul_apply, he]
    · intro he
      have hy' := he 1
      rw [one_mul] at hy'
      apply j.injective
      simpa only [f, Subgroup.coe_one, map_one, RingAut.one_apply, sub_left_inj] using hy'
  constructor
  · intro he
    exact ⟨hfix he, (hiff ⟨g, hfix he⟩).mp he⟩
  · rintro ⟨h1,h2⟩
    exact (hiff ⟨g, h1⟩).mpr h2

#print axioms principal_argument
#print axioms exact_stabilizer
end Hilbert12
