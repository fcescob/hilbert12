import Research.Geometry.DyadicExponent
import Mathlib.Data.Nat.ModEq

namespace TorsionFields.Geometry.Dyadic

private lemma exponent_double (n : ℕ) : exponent (2 * n) = 4 * exponent n := by
  by_cases hn : n = 0
  · simp [hn, exponent]
  · rw [exponent_mul (by decide : 2 ≠ 0) hn, exponent_two]

/-- The extra factor of two for each doubling preserves every dyadic congruence. -/
theorem exponent_modEq_two_pow {k m n : ℕ} (h : m ≡ n [MOD 2 ^ k]) :
    exponent m ≡ exponent n [MOD 2 ^ k] := by
  induction k generalizing m n with
  | zero => rw [pow_zero]; exact Nat.modEq_one
  | succ k ih =>
    rw [pow_succ'] at h ⊢
    have hp := h.dvd_iff (Nat.dvd_mul_right 2 _)
    by_cases hm : 2 ∣ m
    · have hn := hp.mp hm
      obtain ⟨m, rfl⟩ := hm
      obtain ⟨n, rfl⟩ := hn
      rw [exponent_double, exponent_double]
      have he := ih (Nat.ModEq.mul_left_cancel' (by decide : 2 ≠ 0) h)
      exact (he.mul_left' 4).of_dvd (Nat.mul_dvd_mul_right (by decide : 2 ∣ 4) _)
    · have hn := mt hp.mpr hm
      rw [exponent_of_odd (Nat.not_even_iff_odd.mp (mt even_iff_two_dvd.mp hm)),
        exponent_of_odd (Nat.not_even_iff_odd.mp (mt even_iff_two_dvd.mp hn))]
      exact h

/-- If the action factors through a level `2^a d` with `d` odd, put
`x = z^(4^a)`. Comparing `d+2` with `2` and `d+6` with `6`, all scaled by
`2^a`, gives `x^(d+2) = x^4` and `x^(d+6) = x^12`. Thus `x^4 = 1`.
This eliminates the odd part directly, without first assuming torsion. -/
theorem pow_two_eq_one_of_level {G : Type} [Group G] {z : G} {N : ℕ} (hN : 0 < N)
    (h : ∀ m n : ℕ, 0 < m → 0 < n → m ≡ n [MOD N] → z ^ exponent m = z ^ exponent n) :
    ∃ k : ℕ, z ^ (2 ^ k) = 1 := by
  obtain ⟨a, d, hd, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hN.ne'
  let x := z ^ exponent (2 ^ a)
  have he (n : ℕ) (hn : 0 < n) (heven : Even n) : x ^ (d + n) = x ^ exponent n := by
    have hc : d + n ≡ n [MOD d] := by
      simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr (dvd_refl d)).add_right n
    have ha := Nat.two_pow_pos a
    have hdn := Nat.add_pos_right d hn
    have eq := h _ _ (Nat.mul_pos ha hdn) (Nat.mul_pos ha hn) (hc.mul_left' _)
    rw [exponent_mul ha.ne' hdn.ne', exponent_mul ha.ne' hn.ne',
      exponent_of_odd (hd.add_even heven), pow_mul, pow_mul] at eq
    exact eq
  have h2 : x ^ (d + 2) = x ^ 4 := by rw [he 2 (by decide) even_two, exponent_two]
  have h6 : x ^ (d + 6) = x ^ 12 := by
    rw [he 6 (by decide) ⟨3, rfl⟩, show 6 = 2 * 3 from rfl, exponent_double,
      exponent_of_odd (show Odd 3 from ⟨1, rfl⟩)]
  have h4 : x ^ 4 = 1 := by
    apply (mul_eq_left (a := x ^ 8)).mp
    calc
      x ^ 8 * x ^ 4 = x ^ 12 := (pow_add x 8 4).symm
      _ = x ^ (d + 6) := h6.symm
      _ = x ^ (d + 2) * x ^ 4 := pow_add x (d + 2) 4
      _ = x ^ 8 := by rw [h2, ← pow_add]
  refine ⟨a + a + 2, ?_⟩
  rw [pow_add 2 (a + a), pow_mul, pow_add 2 a]
  simpa only [x, exponent, padicValNat.prime_pow, show (2 : ℕ) ^ 2 = 4 by decide] using h4

#print axioms exponent_modEq_two_pow
#print axioms pow_two_eq_one_of_level
end TorsionFields.Geometry.Dyadic
