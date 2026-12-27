import Universal.Five
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.ReduceModChar

namespace TorsionFields.Five
open Polynomial

-- Lucas certificates along the large-prime branch of the factorization of p - 1.
-- `reduce_mod_char` proves the powers by binary modular exponentiation.
private lemma prime1194383 : Nat.Prime 1194383 := by
  refine lucas_primality _ 5 (by reduce_mod_char) ?_
  intro q hq hd
  rw [show 1194383 - 1 = 2 * (7 * 85313) by decide] at hd
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
    Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 7 by norm_num1),
    Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 85313 by norm_num1)] at hd
  rcases hd with rfl | rfl | rfl <;> reduce_mod_char <;> decide

private lemma prime52552853 : Nat.Prime 52552853 := by
  refine lucas_primality _ 2 (by reduce_mod_char) ?_
  intro q hq hd
  rw [show 52552853 - 1 = (2 * 2) * (11 * 1194383) by decide] at hd
  simp only [hq.dvd_mul, or_self, Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
    Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 11 by norm_num1),
    Nat.prime_dvd_prime_iff_eq hq prime1194383] at hd
  rcases hd with rfl | rfl | rfl <;> reduce_mod_char <;> decide

private lemma prime_factors {q : ℕ} (hq : q.Prime) (hd : q ∣ p - 1) :
    q = 2 ∨ q = 3 ∨ q = 7 ∨ q = 37 ∨ q = 52552853 := by
  rw [show p - 1 = (2 * 2) * ((3 * 3) * (7 * (37 * 52552853))) by decide] at hd
  simpa only [hq.dvd_mul, or_self, Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
    Nat.prime_dvd_prime_iff_eq hq Nat.prime_three,
    Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 7 by norm_num1),
    Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 37 by norm_num1),
    Nat.prime_dvd_prime_iff_eq hq prime52552853] using hd

private lemma neg_eleven_pow : (-11 : ZMod p) ^ (p - 1) = 1 := by
  unfold p
  reduce_mod_char

private lemma neg_eleven_pow_div_prime (q : ℕ) (hq : q.Prime) (hd : q ∣ p - 1) :
    (-11 : ZMod p) ^ ((p - 1) / q) ≠ 1 := by
  rcases prime_factors hq hd with rfl | rfl | rfl | rfl | rfl <;>
    unfold p <;> reduce_mod_char <;> decide

lemma p_prime : Nat.Prime p := lucas_primality p (-11) neg_eleven_pow neg_eleven_pow_div_prime

lemma orderOf_neg_eleven : orderOf (-11 : ZMod p) = p - 1 :=
  orderOf_eq_of_pow_and_pow_div_prime (by decide) neg_eleven_pow neg_eleven_pow_div_prime

lemma r_sq : (29235612600 : ZMod p) ^ 2 = 3 := by
  unfold p
  reduce_mod_char

lemma orderOf_two_add_r : orderOf (2 + 29235612600 : ZMod p) = (p - 1) / 3 := by
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by unfold p; reduce_mod_char) ?_
  intro q hq hd
  rcases prime_factors hq (dvd_trans hd (by decide)) with rfl | rfl | rfl | rfl | rfl <;>
    unfold p <;> reduce_mod_char <;> decide

lemma cubic_natDegree : cubic.natDegree = 3 := by
  unfold cubic
  compute_degree!

lemma cubic_monic : cubic.Monic := by
  unfold cubic
  monicity!

lemma cubic_irreducible : Irreducible cubic := by
  let f : ℤ[X] := X ^ 3 - C (3 * (p : ℤ)) * X - C (2 * 700002 * (p : ℤ))
  have hf : f.Monic := by unfold f; monicity!
  have hdeg : f.natDegree = 3 := by unfold f; compute_degree!
  have hp := Nat.prime_iff_prime_int.mp p_prime
  have hP := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  have hmap : f.map (Int.castRingHom ℚ) = cubic := by
    simp only [f, cubic, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, map_X,
      map_C, Int.coe_castRingHom, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
  rw [← hmap, ← IsPrimitive.Int.irreducible_iff_irreducible_map_cast hf.isPrimitive]
  refine irreducible_of_eisenstein_criterion hP ?_ ?_ ?_ ?_ hf.isPrimitive
  · rw [hf.leadingCoeff, Ideal.mem_span_singleton]
    decide
  · intro n hn
    rw [coe_lt_degree, hdeg] at hn
    rw [Ideal.mem_span_singleton]
    interval_cases n <;> norm_num [f, coeff_sub, coeff_C_mul, coeff_X, coeff_X_pow, coeff_C, p]
  · rw [← natDegree_pos_iff_degree_pos, hdeg]
    decide
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    norm_num [f, coeff_sub, coeff_C_mul, coeff_X, coeff_X_pow, coeff_C, p]

end TorsionFields.Five
