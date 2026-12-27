import Universal.Five

noncomputable section
namespace TorsionFields.Five
open IntermediateField Polynomial
open scoped Classical

private lemma sum_three (f : ZMod 3 → ℂ) : ∑ i, f i = f 0 + f 1 + f 2 :=
  Fin.sum_univ_three f

private lemma R_zero : block.R X₀ 1 0 = 1 := by
  simp [Block.R, Hilbert12.Circular.R]

private lemma shifted_sum (j : ZMod 3) : shifted j =
    (∑ a : ZMod block.m, (principal block.m ^ j.val) ^ a.val * block.R X₀ 1 a) /
      (block.m : ℂ) := by
  change _ = (∑ a : ZMod 3, (principal 3 ^ j.val) ^ a.val * block.R X₀ 1 a) / ((3 : ℕ) : ℂ)
  rw [sum_three]
  change _ = ((principal 3 ^ j.val) ^ 0 * block.R X₀ 1 0 +
    (principal 3 ^ j.val) ^ 1 * block.R X₀ 1 1 +
    (principal 3 ^ j.val) ^ 2 * block.R X₀ 1 2) / ((3 : ℕ) : ℂ)
  rw [R_zero, pow_zero, one_mul, pow_one, ← pow_mul, Nat.mul_comm j.val, Nat.cast_ofNat]
  rfl

theorem shifted_zero : shifted 0 = A := by
  simp only [shifted_sum, ZMod.val_zero, pow_zero, one_pow, one_mul, A, Block.C]

theorem rootAt_zero : rootAt 0 = w := by rw [rootAt, shifted_zero, w]

variable (hx : ‖X₀‖ < 1)

theorem map_A (σ : Gal(ℂ/K)) : σ A = shifted (block.frobIndex x hx σ) := by
  rw [A, X₀, block.map_C x hx, block.phase_eq_frobIndex x hx]
  exact (shifted_sum (block.frobIndex x hx σ)).symm

theorem map_w (σ : Gal(ℂ/K)) : σ w = rootAt (block.frobIndex x hx σ) := by
  rw [w, map_mul, show σ (u : ℂ) = (u : ℂ) from σ.commutes u, map_sub, map_mul,
    map_one, map_ofNat, map_A hx σ]
  rfl

private lemma zeta_sum : principal 3 ^ 2 + principal 3 + 1 = 0 := by
  apply (mul_eq_zero.mp (show (principal 3 - 1) * (principal 3 ^ 2 + principal 3 + 1) = 0 by
    linear_combination (principal_primitive 3).pow_eq_one)).resolve_left
  exact sub_ne_zero.mpr ((principal_primitive 3).ne_one (by decide))

variable (hEval : ∀ X T : ℂ, block.eval X T = X*T/16384)
  (hb : (u : ℂ) * (1 + X₀ * principal 3 / 16384) = 700002 + Complex.I * 37)
  (hc : (u : ℂ) * (1 + X₀ * principal 3 ^ 2 / 16384) = 700002 - Complex.I * 37)

include hb hc in
private lemma zeta_diff : principal 3 - principal 3 ^ 2 = Complex.I * s := by
  have hu : (u : ℂ) = 700002 + 37 * s / 3 := by
    change algebraMap K ℂ (700002 + 37 * sqrtThree / 3) = _
    rw [map_add, map_div₀, map_mul, map_ofNat, map_ofNat, map_ofNat]
    rfl
  have hsum : (u : ℂ) * X₀ / 16384 = 2 * 37 * s / 3 := by
    linear_combination -hb - hc + ((u : ℂ) * X₀ / 16384) * zeta_sum + 2 * hu
  have hd : s * (principal 3 - principal 3 ^ 2) = 3 * Complex.I := by
    linear_combination 3 / 74 * (hb - hc - (principal 3 - principal 3 ^ 2) * hsum)
  linear_combination s / 3 * hd - (principal 3 - principal 3 ^ 2) / 3 * s_sq

private lemma pair_R :
    block.R X₀ 1 1 = block.root X₀ 1 1 * block.root X₀ 1 (-1) ^ 2 ∧
    block.R X₀ 1 2 = block.root X₀ 1 1 ^ 2 * block.root X₀ 1 (-1) := by
  have h : (Finset.univ : Finset (ZMod block.m)ˣ) = {1, -1} := by decide
  simp only [Block.R, Hilbert12.Circular.R, h,
    Finset.prod_pair (show (1 : (ZMod block.m)ˣ) ≠ -1 by decide)]
  change block.root X₀ 1 1 ^ 1 * block.root X₀ 1 (-1) ^ 2 = _ ∧
    block.root X₀ 1 1 ^ 2 * block.root X₀ 1 (-1) ^ 1 = _
  simp only [pow_one, and_self]

include hx hEval hb hc in
private lemma scaled_pair :
    ((u : ℂ) * block.R X₀ 1 1) * ((u : ℂ) * block.R X₀ 1 2) = (p : ℂ) ∧
    ((u : ℂ) * block.R X₀ 1 1) ^ 3 = (p : ℂ) * (700002 - Complex.I * 37) ∧
    ((u : ℂ) * block.R X₀ 1 2) ^ 3 = (p : ℂ) * (700002 + Complex.I * 37) := by
  have h₁ := block.root_pow hx 1
  have h₂ := block.root_pow hx (-1)
  change block.root X₀ 1 1 ^ 3 = 1 + block.eval X₀ (principal 3 ^ 1) at h₁
  change block.root X₀ 1 (-1) ^ 3 = 1 + block.eval X₀ (principal 3 ^ 2) at h₂
  rw [hEval, pow_one] at h₁
  rw [hEval] at h₂
  have hp : (p : ℂ) = (700002 + Complex.I * 37) * (700002 - Complex.I * 37) := by
    norm_num [p]
    linear_combination 1369 * Complex.I_sq
  rw [hp, ← hb, ← hc, ← h₁, ← h₂, pair_R.1, pair_R.2]
  exact ⟨by ring, by ring, by ring⟩

private def S₁ (j : ZMod 3) := principal 3 ^ j.val * ((u : ℂ) * block.R X₀ 1 1)
private def S₂ (j : ZMod 3) := (principal 3 ^ j.val) ^ 2 * ((u : ℂ) * block.R X₀ 1 2)

private lemma rootAt_eq (j : ZMod 3) : rootAt j = S₁ j + S₂ j := by
  rw [rootAt, shifted, S₁, S₂, Nat.mul_comm 2, pow_mul]
  ring

include hx hEval hb hc in
private lemma shifted_pair (j : ZMod 3) :
    S₁ j * S₂ j = (p : ℂ) ∧
    S₁ j ^ 3 = (p : ℂ) * (700002 - Complex.I * 37) ∧
    S₂ j ^ 3 = (p : ℂ) * (700002 + Complex.I * 37) := by
  have hz : (principal 3 ^ j.val) ^ 3 = 1 := by
    rw [pow_right_comm, (principal_primitive 3).pow_eq_one, one_pow]
  obtain ⟨h, h₁, h₂⟩ := scaled_pair hx hEval hb hc
  unfold S₁ S₂
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_mul_mul_comm, ← pow_succ', hz, one_mul, h]
  · rw [mul_pow, hz, one_mul, h₁]
  · rw [mul_pow, pow_right_comm (principal 3 ^ j.val) 2 3, hz, one_pow, one_mul, h₂]

include hx hEval hb hc in
theorem aeval_rootAt (j : ZMod 3) : aeval (rootAt j) cubic = 0 := by
  obtain ⟨h, h₁, h₂⟩ := shifted_pair hx hEval hb hc j
  rw [rootAt_eq, cubic]
  simp only [map_sub, map_pow, aeval_X, map_mul, map_natCast, map_ofNat]
  linear_combination h₁ + h₂ + 3 * (S₁ j + S₂ j) * h

private lemma rootAt_step (j : ZMod 3) :
    rootAt (j + 1) = principal 3 * S₁ j + principal 3 ^ 2 * S₂ j := by
  have hz : principal 3 ^ (j + 1).val = principal 3 ^ j.val * principal 3 := by
    have h := (AddChar.zmodChar 3 (principal_primitive 3).pow_eq_one).map_add_eq_mul j 1
    change _ = principal 3 ^ j.val * principal 3 ^ 1 at h
    rwa [pow_one] at h
  rw [rootAt_eq, S₁, S₂, S₁, S₂, hz]
  ring

include hx hEval hb hc in
theorem rootAt_succ (j : ZMod 3) :
    2 * rootAt (j + 1) = -rootAt j + 2 * 37 * (p : ℂ) * s / (rootAt j ^ 2 - p) := by
  obtain ⟨h, h₁, h₂⟩ := shifted_pair hx hEval hb hc j
  have key : (S₁ j - S₂ j) * (rootAt j ^ 2 - p) = -(2 * 37 * (p : ℂ)) * Complex.I := by
    rw [rootAt_eq]
    linear_combination h₁ - h₂ + (S₁ j - S₂ j) * h
  have hd : rootAt j ^ 2 - p ≠ 0 := by
    intro he
    rw [he, mul_zero] at key
    exact (mul_ne_zero (neg_ne_zero.mpr (by norm_num [p])) Complex.I_ne_zero) key.symm
  calc
    _ = -rootAt j + Complex.I * s * (S₁ j - S₂ j) := by
      rw [rootAt_step, rootAt_eq]
      linear_combination (S₁ j + S₂ j) * zeta_sum + (S₁ j - S₂ j) * zeta_diff hb hc
    _ = _ := by
      rw [add_right_inj, eq_div_iff hd, mul_assoc, key]
      linear_combination -(2 * 37 * (p : ℂ) * s) * Complex.I_sq

private lemma det_three (f : ZMod 3 → ℂ) :
    (Matrix.of fun i j : ZMod 3 => f (i + j)).det =
      -(f 0 + f 1 + f 2) * (((2 * f 0 - f 1 - f 2) ^ 2 + 3 * (f 1 - f 2) ^ 2) / 4) := by
  calc
    _ = f 0 * f 2 * f 1 - f 0 * f 0 * f 0 - f 1 * f 1 * f 1 + f 1 * f 0 * f 2 +
        f 2 * f 1 * f 0 - f 2 * f 2 * f 2 :=
      Matrix.det_fin_three (Matrix.of fun i j : ZMod 3 => f (i + j))
    _ = _ := by ring

private lemma det_unscaled :
    (Matrix.of fun i j : ZMod 3 => shifted (i + j)).det = -(block.R X₀ 1 1 * block.R X₀ 1 2) := by
  let r := block.R X₀ 1 1
  let t := block.R X₀ 1 2
  have h₀ : shifted 0 = (1 + r + t) / 3 := by
    simp only [shifted, ZMod.val_zero, mul_zero, pow_zero, one_mul, r, t]
  have h₁ : shifted 1 = (1 + principal 3 * r + principal 3 ^ 2 * t) / 3 := by
    change (1 + principal 3 ^ 1 * r + principal 3 ^ 2 * t) / 3 = _
    rw [pow_one]
  have h₂ : shifted 2 = (1 + principal 3 ^ 2 * r + principal 3 * t) / 3 := by
    change (1 + principal 3 ^ 2 * r + principal 3 ^ 4 * t) / 3 = _
    rw [show principal 3 ^ 4 = principal 3 by
      rw [pow_succ, (principal_primitive 3).pow_eq_one, one_mul]]
  have hs : shifted 0 + shifted 1 + shifted 2 = 1 := by
    rw [h₀, h₁, h₂]
    linear_combination (r + t) / 3 * zeta_sum
  have ha : 2 * shifted 0 - shifted 1 - shifted 2 = r + t := by
    rw [h₀, h₁, h₂]
    linear_combination -((r + t) / 3) * zeta_sum
  have hd : shifted 1 - shifted 2 = (principal 3 - principal 3 ^ 2) * (r - t) / 3 := by
    rw [h₁, h₂]
    ring
  have hz : (principal 3 - principal 3 ^ 2) ^ 2 = -3 := by
    linear_combination zeta_sum + (principal 3 - 2) * (principal_primitive 3).pow_eq_one
  rw [det_three, hs, ha, hd, div_pow, mul_pow, hz]
  change _ = -(r * t)
  ring

include hx hEval hb hc in
theorem det_shifted (hu : u ≠ 0) :
    (Matrix.of fun i j : ZMod 3 => shifted (i + j)).det = -(p : ℂ) / (u : ℂ) ^ 2 := by
  have hu' : (u : ℂ) ≠ 0 := (map_ne_zero (algebraMap K ℂ)).mpr hu
  rw [det_unscaled, eq_div_iff (pow_ne_zero _ hu')]
  linear_combination -(scaled_pair hx hEval hb hc).1

end TorsionFields.Five
