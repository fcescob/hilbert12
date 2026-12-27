import Research.CubicPrefix

noncomputable section
namespace TorsionFields.RayWave.Cubic
open Finset
open Five (K L X₀ block good_x w u)
open scoped Classical

lemma card_units : Fintype.card (ZMod 480)ˣ = 128 := by
  rw [ZMod.card_units_eq_totient, show 480 = 2^5 * (3*5) by decide,
    Nat.totient_mul (by decide : Nat.Coprime (2^5) (3*5)),
    Nat.totient_mul (by decide : Nat.Coprime 3 5),
    Nat.totient_prime_pow (by decide : Nat.Prime 2) (by decide : 0 < 5),
    Nat.totient_prime (by decide : Nat.Prime 3), Nat.totient_prime (by decide : Nat.Prime 5)]
  decide

/-- The two nonzero cubic residues have equal multiplicity: negation of the
unit interchanges them, and no unit reduces to zero. -/
theorem sum_units (f : ZMod 3 → ℂ) :
    (∑ a : (ZMod 480)ˣ, f a.val.val) = 64 * (f 1 + f 2) := by
  let r (a : (ZMod 480)ˣ) : ZMod 3 := a.val.val
  have hp (a : (ZMod 480)ˣ) : f (r a) + f (r (-a)) = f 1 + f 2 := by
    have hn : r (-a) = -r a := by
      simp only [r, Units.val_neg, ZMod.natCast_val]
      exact ZMod.cast_neg (by decide : 3 ∣ 480) _
    have hne : r a ≠ 0 := (ZMod.unitOfCoprime a.val.val
      ((ZMod.val_coe_unit_coprime a).of_dvd_right (by decide : 3 ∣ 480))).ne_zero
    rw [hn]
    rcases (show ∀ x : ZMod 3, x ≠ 0 → x = 1 ∨ x = 2 by decide) _ hne with h | h
    · rw [h, show -(1 : ZMod 3) = 2 by decide]
    · rw [h, show -(2 : ZMod 3) = 1 by decide, add_comm]
  have he : (∑ a, f (r (-a))) = ∑ a, f (r a) :=
    Fintype.sum_equiv (Equiv.neg _) _ _ fun _ => rfl
  have hs : (∑ a, f (r a)) + ∑ a, f (r (-a)) = 128 * (f 1 + f 2) := by
    rw [← sum_add_distrib]
    simp_rw [hp]
    rw [sum_const, card_univ, card_units, nsmul_eq_mul, Nat.cast_ofNat]
  rw [he] at hs
  change (∑ a, f (r a)) = _
  linear_combination hs / 2

abbrev period (X : ℂ) (i : ZMod 3) := block.R X 1 i

private lemma period_zero (X : ℂ) : period X 0 = 1 := by
  change block.R X 1 0 = 1
  simp [Block.R, Hilbert12.Circular.R]

private lemma slot_weight (X : ℂ) (a i : ZMod block.m) :
    weight X ((0, fun j => ⟨block, a * (if j = 0 then i else 0)⟩) : Word 5) =
      block.R X 1 (a * i) / (3*4060)^5 := by
  have hz : block.R X 1 0 = 1 := period_zero X
  simp only [weight, Fin.val_zero, pow_zero, one_mul, prod_div_distrib, prod_const,
    card_univ, Fintype.card_fin, Five.card_block_five]
  rw [prod_eq_single_of_mem 0 (mem_univ _) (fun j _ hj => by simp [hj, hz]), ite_eq_left rfl]
  change block.R X 1 (a * i) / ((3 : ℕ) : ℂ)^5 / ((4060 : ℕ) : ℂ)^5 = _
  push_cast
  ring

lemma twist_weight (X : ℂ) (i : ZMod 3) (a : (ZMod 480)ˣ) :
    weight X ((packet i).twist a) = period X ((a.val.val : ZMod 3) * i) / (3*4060)^5 :=
  slot_weight X a.val.val i

/-- At the trivial tag the unit sum pairs the two periods, including the
case `i = 0` in which all 128 terms are equal. -/
theorem packet_one (X : ℂ) (i : ZMod 3) : (packet i).value X 1 =
    64 * (period X i + period X (2*i)) / (3*4060)^5 := by
  change (∑ a : (ZMod 480)ˣ, weight X ((packet i).twist a) * (1 : ℂ) ^ a.val.val) = _
  simp_rw [twist_weight, one_pow, mul_one]
  rw [← sum_div, sum_units (fun a => period X (a * i)), one_mul]

private lemma periods_sum : w / (u : ℂ) = period X₀ 1 + period X₀ 2 := by
  have hu : (u : ℂ) ≠ 0 := (map_ne_zero (algebraMap K ℂ)).mpr Five.u_ne_zero
  rw [Five.w, mul_div_cancel_left₀ _ hu, ← Five.shifted_zero, Five.shifted]
  simp only [ZMod.val_zero, mul_zero, pow_zero, one_mul]
  change 3 * ((1 + period X₀ 1 + period X₀ 2) / 3) - 1 = _
  ring

variable {C : Code} (hC : Prefix C)
include hC

theorem value_one : C.value good_x L 1 = (64 + 24 * w / (u : ℂ)) / (480^2 * (3*4060)^5) := by
  rw [C.value_one, Code.sample, support_eq hC, sum_insert (by decide),
    sum_insert (by decide), sum_singleton]
  simp only [Pi.one_apply]
  rw [hC 0 (by decide), hC 1 (by decide), hC 2 (by decide), mul_div_assoc (24 : ℂ) w, periods_sum]
  simp only [Five.X₀, Code.scale, width, packet_one, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    mul_zero, mul_one, period_zero, show (2 : ZMod 3) * 2 = 1 by decide]
  push_cast
  ring

/-- Any base mark, with trivial labels at exactly the first three packets. -/
theorem wave_base {n : ℕ} (hn : C.Mark {0, 1, 2} 1 n) :
    C.wave X₀ n = (64 + 24 * w / (u : ℂ)) / (480^2 * (3*4060)^5) := by
  rw [C.wave_mark _ hn, ← support_eq hC]
  exact (C.value_one good_x L).symm.trans (value_one hC)

/-- Evaluating a conjugate uses the Galois action on the base value, so no
choices of representatives for the unit powers are needed. -/
theorem value_eq (σ : Gal(ℂ/K)) {j : ZMod 3} (hj : Five.shiftIndex σ = j) :
    C.value good_x L (σ.restrictNormal L) =
      (64 + 24 * Five.rootAt j / (u : ℂ)) / (480^2 * (3*4060)^5) := by
  have ha := C.value_action good_x L σ 1
  rw [mul_one, value_one hC] at ha
  rw [← ha]
  have hw : σ w = Five.rootAt j := hj ▸ Five.map_w Five.norm_X₀_lt_one σ
  have hu : σ (u : ℂ) = (u : ℂ) := σ.commutes u
  simp only [map_div₀, map_add, map_mul, map_pow, map_ofNat, hw, hu]

theorem wave_eq (σ : Gal(ℂ/K)) {j : ZMod 3} (hj : Five.shiftIndex σ = j) {n : ℕ}
    (hn : C.Mark (C.support good_x L) (C.phases good_x L (σ.restrictNormal L)) n) :
    C.wave X₀ n = (64 + 24 * Five.rootAt j / (u : ℂ)) / (480^2 * (3*4060)^5) :=
  (C.wave_eq good_x L hn).trans (value_eq hC σ hj)

#print axioms prefix_exists_for
#print axioms phases_eq
#print axioms wave_base
#print axioms wave_eq
end TorsionFields.RayWave.Cubic
