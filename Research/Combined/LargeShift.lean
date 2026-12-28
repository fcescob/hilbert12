import Research.Combined.CMBase

noncomputable section
namespace TorsionFields.Combined
open Hilbert12.CM

namespace GoodCurve

/-- Clearing the chord denominator cancels the cubic and quadratic terms in `y`. -/
private lemma chord_error {x y a b g k r : ℂ} (hxy : x ≠ y)
    (ha : a ^ 2 = 4 * x ^ 3 - g * x - k) (hb : b ^ 2 = 4 * y ^ 3 - g * y - k)
    (hr : r = ((a - b) / (x - y)) ^ 2 / 4 - x - y) :
    (r - x) * (4 * (x - y) ^ 2) =
      4 * (3 * x ^ 2 * y - x ^ 3) - g * (x + y) - 2 * (k + a * b) := by
  rw [hr]
  have he : ((a - b) / (x - y)) ^ 2 * (x - y) ^ 2 = (a - b) ^ 2 := by
    rw [← mul_pow, div_mul_cancel₀ _ (sub_ne_zero.mpr hxy)]
  linear_combination he + ha + hb

variable {V : ValuationSubring ℂ} {L : PeriodPair}

/-- Translating an integral point by one reducing to the origin preserves its reduced
`x`-coordinate. -/
lemma shift_error (h : GoodCurve V L) {z t : ℂ} (hz : z ∉ L.lattice) (ht : t ∉ L.lattice)
    (hsmall : V.valuation (L.weierstrassP z) ≤ 1) (hbig : 1 < V.valuation (L.weierstrassP t)) :
    V.valuation (L.weierstrassP (z + t) - L.weierstrassP z) < 1 := by
  let v := V.valuation
  have h4 : v 4 = 1 := by
    rw [show (4 : ℂ) = 2 ^ 2 by norm_num, map_pow, h.two, one_pow]
  have hlt := hsmall.trans_lt hbig
  have hne : L.weierstrassP z ≠ L.weierstrassP t := fun he => hlt.ne (congrArg v he)
  have hsq : v (L.weierstrassP t) < v (L.weierstrassP t) ^ 2 :=
    lt_self_pow₀ hbig (by decide)
  have hz' : v (L.derivWeierstrassP z) ≤ 1 := by
    apply (sq_le_one_iff₀ zero_le).mp
    rw [← map_pow, L.derivWeierstrassP_sq z hz]
    refine v.map_sub_le (v.map_sub_le ?_ ?_) h.g₃
    · rw [map_mul, h4, one_mul, map_pow]
      exact pow_le_one₀ zero_le hsmall
    · rw [map_mul]
      exact (mul_le_of_le_one_left zero_le h.g₂).trans hsmall
  have ht' : v (L.derivWeierstrassP t) < v (L.weierstrassP t) ^ 2 := by
    apply lt_of_pow_lt_pow_left₀ 2 zero_le
    rw [← map_pow, L.derivWeierstrassP_sq t ht, ← pow_mul]
    have hlt4 : v (L.weierstrassP t) < v (L.weierstrassP t) ^ (2 * 2) :=
      lt_self_pow₀ hbig (by decide)
    refine v.map_sub_lt (v.map_sub_lt ?_ ?_) (h.g₃.trans_lt (hbig.trans hlt4))
    · rw [map_mul, h4, one_mul, map_pow]
      exact pow_lt_pow_right₀ hbig (by decide)
    · rw [map_mul]
      exact (mul_le_of_le_one_left zero_le h.g₂).trans_lt hlt4
  have hden : v (4 * (L.weierstrassP z - L.weierstrassP t) ^ 2) =
      v (L.weierstrassP t) ^ 2 := by
    rw [map_mul, h4, one_mul, map_pow, v.map_sub_eq_of_lt_right hlt]
  apply (mul_lt_iff_lt_one_left (zero_le.trans_lt (hbig.trans hsq))).mp
  rw [← hden, ← map_mul, chord_error hne (L.derivWeierstrassP_sq z hz)
    (L.derivWeierstrassP_sq t ht) (weierstrassP_add_chord L hz ht hne).1, hden]
  refine v.map_sub_lt (v.map_sub_lt ?_ ?_) ?_
  · rw [map_mul, h4, one_mul]
    apply v.map_sub_lt
    · rw [map_mul, map_mul, h.three, one_mul, map_pow]
      exact (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le hsmall)).trans_lt hsq
    · rw [map_pow]
      exact (pow_le_one₀ zero_le hsmall).trans_lt (hbig.trans hsq)
  · rw [map_mul, v.map_add_eq_of_lt_right hlt]
    exact (mul_le_of_le_one_left zero_le h.g₂).trans_lt hsq
  · rw [map_mul, h.two, one_mul]
    refine v.map_add_lt (h.g₃.trans_lt (hbig.trans hsq)) ?_
    rw [map_mul]
    exact (mul_le_of_le_one_left zero_le hz').trans_lt ht'

/-- The sum of two points reducing to the origin also reduces to the origin, provided
that their `x`-coordinates are distinct. -/
lemma large_sum (h : GoodCurve V L) {t u : ℂ} (ht : t ∉ L.lattice) (hu : u ∉ L.lattice)
    (htbig : 1 < V.valuation (L.weierstrassP t)) (hubig : 1 < V.valuation (L.weierstrassP u))
    (hne : L.weierstrassP t ≠ L.weierstrassP u) :
    1 < V.valuation (L.weierstrassP (t + u)) := by
  have hsum : t + u ∉ L.lattice := fun hmem =>
    hne ((weierstrassP_eq_iff_sub_or_add_mem_lattice L ht hu).mpr (.inr hmem))
  have hneg : -u ∉ L.lattice := fun hm => hu (by simpa using L.lattice.neg_mem hm)
  by_contra! hsmall
  have herr := h.shift_error hsum hneg hsmall (by rwa [L.weierstrassP_neg])
  rw [add_neg_cancel_right, V.valuation.map_sub_eq_of_lt_left (hsmall.trans_lt htbig)] at herr
  exact htbig.not_ge herr.le

end GoodCurve
end TorsionFields.Combined
