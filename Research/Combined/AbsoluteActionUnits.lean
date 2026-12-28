import Research.Combined.CMBase
import Mathlib.RingTheory.Algebraic.Denominator
import Mathlib.RingTheory.Valuation.Integral

/-! Uniform integrality and nonvanishing at large residue characteristics. -/
noncomputable section
namespace TorsionFields.Combined
open IsLocalRing

lemma valuation_natCast_eq_one_of_lt {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) (hnp : n < p)
    (V : ValuationSubring ℂ) (hV : V.valuation (p : ℂ) < 1) : V.valuation (n : ℂ) = 1 := by
  have small (k : ℕ) : V.valuation (k : ℂ) < 1 ↔ (k : ResidueField V) = 0 := by
    rw [← map_natCast (residue V) k, residue_eq_zero_iff, V.valuation_lt_one_iff]
    simp
  have : CharP (ResidueField V) p := (CharP.charP_iff_prime_eq_zero hp).mpr ((small p).mp hV)
  have hle : V.valuation (n : ℂ) ≤ 1 := (V.valuation_le_one_iff _).mpr (natCast_mem V n)
  refine hle.eq_or_lt.resolve_right fun h => hnp.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) ?_)
  exact (CharP.cast_eq_zero_iff (ResidueField V) p n).mp ((small n).mp h)

lemma valuation_le_one_of_denominator_lt {x : ℂ} (hx : IsAlgebraic ℚ x) {p : ℕ}
    (hp : p.Prime) (hd : Algebra.natDenominator x < p)
    (V : ValuationSubring ℂ) (hV : V.valuation (p : ℂ) < 1) : V.valuation x ≤ 1 := by
  have hi := Algebra.isIntegral_natDenominator_smul x
  rw [nsmul_eq_mul] at hi
  have hb := (Valuation.integer.integers V.valuation).isIntegral_iff_v_le_one.mp hi.tower_top
  have hz : IsAlgebraic ℤ x := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).mpr hx
  rwa [map_mul, valuation_natCast_eq_one_of_lt hp hz.natDenominator_ne_zero hd V hV, one_mul] at hb

/-- A fixed nonzero algebraic number is a unit for every valuation above any
sufficiently large rational prime, uniformly over all prolongations. -/
theorem valuation_eq_one_of_large_prime (x : ℂ) (hx : IsAlgebraic ℚ x) (h0 : x ≠ 0) :
    ∃ N : ℕ, ∀ p : ℕ, p.Prime → N < p → ∀ V : ValuationSubring ℂ,
      V.valuation (p : ℂ) < 1 → V.valuation x = 1 := by
  refine ⟨max (Algebra.natDenominator x) (Algebra.natDenominator x⁻¹), fun p hp hn V hV => ?_⟩
  obtain ⟨hd, he⟩ := max_lt_iff.mp hn
  refine le_antisymm (valuation_le_one_of_denominator_lt hx hp hd V hV) ?_
  have hi := valuation_le_one_of_denominator_lt hx.inv hp he V hV
  calc
    1 = V.valuation x * V.valuation x⁻¹ := by rw [← map_mul, mul_inv_cancel₀ h0, map_one]
    _ ≤ V.valuation x := mul_le_of_le_one_right' hi

end TorsionFields.Combined
