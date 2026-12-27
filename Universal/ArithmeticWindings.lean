import Universal.Continuation

/-! Section 7: simultaneous windings for repeated radicands and the action
on the value of the continued finite sum. -/

noncomputable section
namespace TorsionFields
open Complex Finset Hilbert12.Circular
open scoped Classical

private def branchRoot (m : ℕ) (b : ℂ) := exp (log b / (m : ℂ))

/-- The defect is indexed by the *target* radicand. -/
private def defect (m : ℕ) (σ : RingAut ℂ) (b : ℂ) :=
  σ (branchRoot m (σ.symm b)) / branchRoot m b

private lemma branchRoot_pow (M : ℕ) [NeZero M] {b : ℂ} (hb : b ≠ 0) :
    branchRoot M b ^ M = b := by
  rw [branchRoot, ← exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne M)),
    exp_log hb]

/-- A single exponent at order `M` works at every divisor, with zero
winding for the constant radicand. -/
private lemma exists_turn (M : ℕ) [NeZero M] (σ : RingAut ℂ) {b : ℂ} (hb : b ≠ 0) :
    ∃ t : ℤ, (b = 1 → t = 0) ∧ ∀ m : ℕ, m ∣ M → turn m t = defect m σ b := by
  by_cases h : b = 1
  · subst b
    exact ⟨0, fun _ => rfl, fun m _ => by simp [turn, defect, branchRoot]⟩
  have hd : defect M σ b ^ M = 1 := by
    rw [defect, div_pow, ← map_pow, branchRoot_pow M ((map_ne_zero σ.symm).mpr hb),
      RingEquiv.apply_symm_apply, branchRoot_pow M hb, div_self hb]
  obtain ⟨t, _, ht⟩ := (principal_primitive M).eq_pow_of_pow_eq_one hd
  refine ⟨t, fun hb' => (h hb').elim, ?_⟩
  rintro m ⟨j, hj⟩
  have hj0 : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr fun h0 =>
    NeZero.ne M (by rw [hj, h0, mul_zero])
  have hpow (z : ℂ) : exp (z / (M : ℂ)) ^ j = exp (z / (m : ℂ)) := by
    rw [← exp_nat_mul, hj, Nat.cast_mul, ← div_div, mul_div_cancel₀ _ hj0]
  have hζ : principal M ^ j = principal m := hpow _
  rw [turn, zpow_natCast, ← hζ, pow_right_comm, ht, defect, div_pow, ← map_pow]
  simp only [defect, branchRoot, hpow]

private lemma defect_sign (σ : RingAut ℂ) : defect 2 σ (1 + -2) = eps σ := by
  have hi : branchRoot 2 (-1) = I := by
    rw [branchRoot, log_neg_one, Nat.cast_ofNat, ← div_mul_eq_mul_div, exp_pi_div_two_mul_I]
  rw [defect, show (1 : ℂ) + -2 = -1 by norm_num, map_neg, map_one, hi, eps]

variable {K : Type} [Field K] [Algebra K ℂ] (x : K) (hx : ‖algebraMap K ℂ x‖ < 1)
  {k : ℕ}

private lemma defect_arg (σ : Gal(ℂ/K)) (p : Block k) (v : (ZMod p.m)ˣ) :
    defect p.m σ.toRingEquiv (1 + p.arg (algebraMap K ℂ x) (cyc p.m σ.toRingEquiv * v)) =
      σ.toRingEquiv (p.root (algebraMap K ℂ x) 1 v) /
        p.root (algebraMap K ℂ x) 1 (cyc p.m σ.toRingEquiv * v) := by
  have he : σ.toRingEquiv.symm (1 + p.arg (algebraMap K ℂ x) (cyc p.m σ.toRingEquiv * v)) =
      1 + p.arg (algebraMap K ℂ x) v := by
    apply σ.toRingEquiv.injective
    rw [RingEquiv.apply_symm_apply, map_add, map_one, p.map_arg,
      show σ.toRingEquiv (algebraMap K ℂ x) = algebraMap K ℂ x from σ.commutes x]
  simp only [defect, he, branchRoot, Block.root, one_mul]

include hx in
/-- Use one factorial for all active orders, including the square root.
The choice is made once per slope, not once per occurrence. -/
theorem exists_matches (n : ℕ) (σ : Gal(ℂ/K)) :
    ∃ D : ℂ → ℤ, Matches (algebraMap K ℂ x) n σ.toRingEquiv D ∧
      ∀ c, ¬ Active (algebraMap K ℂ x) n c → D c = 0 := by
  let X := algebraMap K ℂ x
  let M := (max n 2).factorial
  let : NeZero M := ⟨(Nat.factorial_pos _).ne'⟩
  have hnz (c : ℂ) (hc : Active X n c) : 1 + c ≠ 0 := by
    rcases hc with rfl | ⟨k, _, p, v, rfl⟩
    · norm_num
    · exact p.radicand_ne_zero hx v
  choose t hzero ht using fun c hc => exists_turn M σ.toRingEquiv (hnz c hc)
  let D (c : ℂ) := if hc : Active X n c then t c hc else 0
  have hD (c : ℂ) (hc : Active X n c) (m : ℕ) (hm : 0 < m) (hm' : m ≤ max n 2) :
      turn m (D c) = defect m σ.toRingEquiv (1 + c) := by
    rw [show D c = t c hc from dite_eq_left hc]
    exact ht c hc m (Nat.dvd_factorial hm hm')
  refine ⟨D, ⟨?_, ?_, ?_⟩, fun c hc => dite_eq_right hc⟩
  · by_cases hc : Active X n 0
    · exact (dite_eq_left hc).trans (hzero 0 hc (add_zero _))
    · exact dite_eq_right hc
  · exact (hD (-2) (.inl rfl) 2 (by decide) (le_max_right _ _)).trans (defect_sign _)
  · intro k hk p
    rw [Block.phase, phaseOf_eq_prod (p.root_ne_zero _ 1)]
    symm
    simp only [R, one_mul]
    refine Fintype.prod_equiv (Equiv.mulLeft (cyc p.m σ.toRingEquiv)) _ _ fun v => ?_
    refine congrArg (· ^ ((cyc p.m σ.toRingEquiv * v)⁻¹.val).val) ?_
    exact ((hD _ (.inr ⟨k, hk, p, cyc p.m σ.toRingEquiv * v, rfl⟩) p.m (NeZero.pos _)
      (p.hi.trans (hk.trans (le_max_left _ _)))).trans (defect_arg x σ p v)).symm

/-- The product at frequency one determines every frequency of a twist. -/
private lemma twist_R (p : Block k) (X : ℂ) (D : ℂ → ℤ) (a : ZMod p.m) :
    R (p.twist X D) a = R (p.twist X D) 1 ^ a.val := by
  rw [R, R, ← prod_pow]
  refine prod_congr rfl fun v _ => ?_
  rw [one_mul, ← pow_mul, Nat.mul_comm]
  apply pow_eq_pow_of_modEq (n := p.m)
  · rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  · rw [Block.twist, turn, ← zpow_natCast, zpow_comm, zpow_natCast,
      (principal_primitive p.m).pow_eq_one, one_zpow]

variable {n : ℕ} {σ : Gal(ℂ/K)} {D : ℂ → ℤ}

include hx in
private lemma map_B_of_matches (hD : Matches (algebraMap K ℂ x) n σ.toRingEquiv D)
    (hk : k ≤ n) : σ (B k (algebraMap K ℂ x) 1) = rolledB k (algebraMap K ℂ x) 1 D := by
  have hC (p : Block k) : σ (p.C (algebraMap K ℂ x) 1) = p.moved (algebraMap K ℂ x) 1 D := by
    rw [p.map_C x hx, Block.moved]
    refine congrArg (· / (p.m : ℂ)) (sum_congr rfl fun a _ => ?_)
    rw [← hD.2.2 k hk p, ← twist_R]
    simp only [Block.R, R, mul_pow, prod_mul_distrib]
  have hi : σ I = eps σ.toRingEquiv * I := map_I σ.toRingEquiv
  simp only [B, rolledB, bit_one, map_mul, map_add, map_one, map_pow, map_div₀, map_sum,
    map_natCast, hD.2.1, hi, hC]

include hx in
/-- The literal orbital formula for any solution of the winding equations,
without requiring that the twists separately realize the action on each root. -/
theorem map_F_of_matches [NeZero n] (hD : Matches (algebraMap K ℂ x) n σ.toRingEquiv D)
    {q : ℂ} (hq : q ^ n = 1) :
    σ (F (algebraMap K ℂ x) q) =
      rolled n (algebraMap K ℂ x) (q ^ (cyc n σ.toRingEquiv).val.val) D 1 := by
  have he : σ q = q ^ (cyc n σ.toRingEquiv).val.val := cyc_spec σ.toRingEquiv hq
  rw [F_orbit x hx (NeZero.pos n) hq, rolled, ← he]
  refine congrArg (2 + σ q + ·) (sum_congr rfl fun k _ => ?_)
  rw [← B_orbit x hx, map_B_of_matches x hx hD (mem_Icc.mp k.property).2]

end TorsionFields
