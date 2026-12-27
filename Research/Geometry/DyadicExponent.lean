import Mathlib.NumberTheory.Padics.PadicVal.Basic

namespace TorsionFields.Geometry.Dyadic

/-- The power of the ideal of norm `n` when the action at two is the fourth power. -/
def exponent (n : ℕ) : ℕ := n * 2 ^ padicValNat 2 n

theorem exponent_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    exponent (m * n) = exponent m * exponent n := by
  rw [exponent, exponent, exponent, padicValNat.mul hm hn, pow_add, Nat.mul_mul_mul_comm]

@[simp] theorem exponent_one : exponent 1 = 1 := by
  rw [exponent, padicValNat_one_right, pow_zero, mul_one]

@[simp] theorem exponent_two : exponent 2 = 4 := by
  rw [exponent, padicValNat_self, pow_one]

theorem exponent_of_odd {n : ℕ} (hn : Odd n) : exponent n = n := by
  have h : ¬2 ∣ n := fun h => Nat.not_even_iff_odd.mpr hn (even_iff_two_dvd.mpr h)
  rw [exponent, padicValNat.eq_zero_of_not_dvd h, pow_zero, mul_one]

theorem exponent_of_prime_ne_two {p : ℕ} (hp : p.Prime) (h : p ≠ 2) : exponent p = p :=
  exponent_of_odd (hp.odd_of_ne_two h)

#print axioms exponent_mul
#print axioms exponent_one
#print axioms exponent_two
#print axioms exponent_of_odd
#print axioms exponent_of_prime_ne_two
end TorsionFields.Geometry.Dyadic
