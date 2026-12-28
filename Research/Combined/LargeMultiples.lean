import Research.Combined.CMBase

noncomputable section
namespace TorsionFields.Combined
open Hilbert12 Hilbert12.CM IsLocalRing
open scoped Classical

variable {V : ValuationSubring ℂ} {L : PeriodPair}

namespace LargeMultiples

/-- An integral complex number together with its specified reduction. -/
private def Red (V : ValuationSubring ℂ) (x : ℂ) (a : ResidueField V) : Prop :=
  ∃ u : V, V.subtype u = x ∧ residue V u = a

namespace Red
variable {x y : ℂ} {a b : ResidueField V}

private lemma nat (V : ValuationSubring ℂ) (n : ℕ) : Red V n n :=
  ⟨n, map_natCast _ _, map_natCast _ _⟩

private lemma one (V : ValuationSubring ℂ) : Red V 1 1 :=
  ⟨1, map_one _, map_one _⟩

private lemma two (V : ValuationSubring ℂ) : Red V 2 2 := by
  simpa only [Nat.cast_ofNat] using nat V 2

private lemma three (V : ValuationSubring ℂ) : Red V 3 3 := by
  simpa only [Nat.cast_ofNat] using nat V 3

private lemma four (V : ValuationSubring ℂ) : Red V 4 4 := by
  simpa only [Nat.cast_ofNat] using nat V 4

private lemma add (hx : Red V x a) (hy : Red V y b) : Red V (x + y) (a + b) := by
  obtain ⟨u, rfl, rfl⟩ := hx
  obtain ⟨v, rfl, rfl⟩ := hy
  exact ⟨u + v, map_add _ _ _, map_add _ _ _⟩

private lemma sub (hx : Red V x a) (hy : Red V y b) : Red V (x - y) (a - b) := by
  obtain ⟨u, rfl, rfl⟩ := hx
  obtain ⟨v, rfl, rfl⟩ := hy
  exact ⟨u - v, map_sub _ _ _, map_sub _ _ _⟩

private lemma mul (hx : Red V x a) (hy : Red V y b) : Red V (x * y) (a * b) := by
  obtain ⟨u, rfl, rfl⟩ := hx
  obtain ⟨v, rfl, rfl⟩ := hy
  exact ⟨u * v, map_mul _ _ _, map_mul _ _ _⟩

private lemma pow (hx : Red V x a) (n : ℕ) : Red V (x ^ n) (a ^ n) := by
  obtain ⟨u, rfl, rfl⟩ := hx
  exact ⟨u ^ n, map_pow _ _ _, map_pow _ _ _⟩

private lemma inv (hx : Red V x a) (ha : a ≠ 0) : Red V x⁻¹ a⁻¹ := by
  obtain ⟨u, rfl, rfl⟩ := hx
  obtain ⟨w, rfl⟩ := (residue_ne_zero_iff_isUnit u).mp ha
  exact ⟨↑w⁻¹, map_units_inv _ _, map_units_inv _ _⟩

private lemma div (hx : Red V x a) (hy : Red V y b) (hb : b ≠ 0) : Red V (x / y) (a / b) := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact hx.mul (hy.inv hb)

private lemma unit (hx : Red V x a) (ha : a ≠ 0) : V.valuation x = 1 := by
  obtain ⟨u, rfl, rfl⟩ := hx
  exact (V.valuation_eq_one_iff u).mp ((residue_ne_zero_iff_isUnit u).mp ha)

private lemma small (hx : Red V x 0) : V.valuation x < 1 := by
  obtain ⟨u, rfl, hu⟩ := hx
  exact (V.valuation_lt_one_iff u).mp ((residue_eq_zero_iff u).mp hu)

private lemma scaled (hx : 1 < V.valuation x) (hy : V.valuation y ≤ 1) {n : ℕ} (hn : n ≠ 0) :
    Red V (y / x ^ n) 0 := by
  have h0 : x ≠ 0 := by intro he; simp [he] at hx
  let u : V := ⟨x⁻¹, V.mem_of_valuation_le_one _ ((V.valuation.one_lt_val_iff h0).mp hx).le⟩
  have hi : Red V x⁻¹ 0 := ⟨u, rfl, (residue_eq_zero_iff u).mpr
    ((V.valuation_lt_one_iff u).mpr ((V.valuation.one_lt_val_iff h0).mp hx))⟩
  let v : V := ⟨y, V.mem_of_valuation_le_one _ hy⟩
  have hv : Red V y (residue V v) := ⟨v, rfl, rfl⟩
  simpa only [div_eq_mul_inv, inv_pow, zero_pow hn, mul_zero] using hv.mul (hi.pow n)

end Red

open WeierstrassCurve.Affine in
private lemma double_ratio {t : ℂ} (ht : t ∉ L.lattice) (h2 : 2 * t ∉ L.lattice)
    (hx : L.weierstrassP t ≠ 0) :
    let x := L.weierstrassP t
    L.weierstrassP (2 * t) / x =
      (3 - (L.g₂ / x ^ 2) / 4) ^ 2 / (4 - L.g₂ / x ^ 2 - L.g₃ / x ^ 3) - 2 := by
  intro x
  have hy : L.derivWeierstrassP t / 2 ≠
      (periodPairShortCurve L).negY x (L.derivWeierstrassP t / 2) := by
    simp only [negY, periodPairShortCurve, zero_mul, sub_zero]
    intro he
    exact h2 (half_period_of_derivWeierstrassP_zero L ht
      ((div_eq_zero_iff.mp (CharZero.eq_neg_self_iff.mp he)).resolve_right (by norm_num)))
  have hadd := periodPairPoint_add L t t
  rw [← two_mul, periodPairPoint_of_not_mem L h2, periodPairPoint_of_not_mem L ht] at hadd
  simp only [Point.mk] at hadd
  rw [Point.add_self_of_Y_ne hy, Point.some.injEq] at hadd
  have hcoord := hadd.1
  rw [slope_of_Y_ne rfl hy] at hcoord
  simp only [addX, negY, periodPairShortCurve, zero_mul, mul_zero, add_zero, sub_zero,
    sub_neg_eq_add, add_halves, neg_div, ← sub_eq_add_neg] at hcoord
  have hscale (a b : ℂ) : a ^ 2 / b / x = (a / x ^ 2) ^ 2 / (b / x ^ 3) := by
    rw [div_pow, div_div_div_comm, show (x ^ 2) ^ 2 / x ^ 3 = x by field_simp]
  have hx' : x ≠ 0 := hx
  rw [hcoord, div_pow, L.derivWeierstrassP_sq t ht, sub_div, sub_div, div_self hx, hscale]
  rw [show (3 * x ^ 2 - L.g₂ / 4) / x ^ 2 = 3 - (L.g₂ / x ^ 2) / 4 by field_simp [hx'],
    show (4 * x ^ 3 - L.g₂ * x - L.g₃) / x ^ 3 = 4 - L.g₂ / x ^ 2 - L.g₃ / x ^ 3 by
      field_simp [hx']]
  ring

private lemma chord_ratio {z t : ℂ} (hz : z ∉ L.lattice) (ht : t ∉ L.lattice)
    (hx : L.weierstrassP t ≠ 0) (hne : L.weierstrassP z ≠ L.weierstrassP t) :
    let x := L.weierstrassP t
    let r := L.weierstrassP z / x
    L.weierstrassP (z + t) / x =
      (2 * (r + 1) * (r - (L.g₂ / x ^ 2) / 4) - L.g₃ / x ^ 3) / (r - 1) ^ 2 -
        L.weierstrassP (z - t) / x := by
  intro x r
  have hnt : -t ∉ L.lattice := fun h => ht (by simpa using neg_mem h)
  have hne' : L.weierstrassP z ≠ L.weierstrassP (-t) := by rwa [L.weierstrassP_neg]
  have hsum : (L.weierstrassP (z + t) + L.weierstrassP (z - t)) * (L.weierstrassP z - x) ^ 2 =
      2 * (L.weierstrassP z + x) * (L.weierstrassP z * x - L.g₂ / 4) - L.g₃ := by
    rw [sub_eq_add_neg z t, (weierstrassP_add_chord L hz ht hne).1,
      (weierstrassP_add_chord L hz hnt hne').1, L.weierstrassP_neg, L.derivWeierstrassP_neg]
    dsimp only [x]
    field_simp [sub_ne_zero.mpr hne]
    linear_combination 2 * L.derivWeierstrassP_sq z hz + 2 * L.derivWeierstrassP_sq t ht
  have hr : r - 1 ≠ 0 := sub_ne_zero.mpr (fun he => hne ((div_eq_one_iff_eq hx).mp he))
  rw [eq_sub_iff_add_eq, eq_div_iff (pow_ne_zero _ hr), ← add_div]
  dsimp only [r, x] at *
  field_simp
  linear_combination 4 * hsum

private lemma four_ne (h : GoodCurve V L) : (4 : ResidueField V) ≠ 0 := by
  intro he
  have hh := Red.four V
  rw [he] at hh
  have hv := hh.small
  rw [show (4 : ℂ) = 2 ^ 2 by norm_num, map_pow, h.two, one_pow] at hv
  exact lt_irrefl _ hv

private lemma red_double (h : GoodCurve V L) {t : ℂ} (ht : t ∉ L.lattice)
    (h2 : 2 * t ∉ L.lattice) (hx : 1 < V.valuation (L.weierstrassP t)) :
    Red V (L.weierstrassP (2 * t) / L.weierstrassP t) ((2 ^ 2)⁻¹) := by
  have hx0 : L.weierstrassP t ≠ 0 := by intro he; simp [he] at hx
  have h4 := four_ne h
  have ha := Red.scaled hx h.g₂ (by decide : 2 ≠ 0)
  have hb := Red.scaled hx h.g₃ (by decide : 3 ≠ 0)
  have hnum := ((Red.three V).sub (ha.div (Red.four V) h4)).pow 2
  have hden := ((Red.four V).sub ha).sub hb
  have hh := (hnum.div hden (by simpa only [sub_zero] using h4)).sub (Red.two V)
  rw [double_ratio ht h2 hx0]
  simp only [zero_div, sub_zero] at hh
  rw [show (3 : ResidueField V) ^ 2 / 4 - 2 = (2 ^ 2)⁻¹ by
    rw [show (2 : ResidueField V) ^ 2 = 4 by ring, ← one_div]; field_simp; ring] at hh
  exact hh

private lemma red_step (h : GoodCurve V L) {z t : ℂ} (hz : z ∉ L.lattice) (ht : t ∉ L.lattice)
    (hx : 1 < V.valuation (L.weierstrassP t)) {a : ResidueField V}
    (ha : a ≠ 0) (hm : a - 1 ≠ 0) (hp : a + 1 ≠ 0)
    (hprev : Red V (L.weierstrassP (z - t) / L.weierstrassP t) (((a - 1) ^ 2)⁻¹))
    (hcur : Red V (L.weierstrassP z / L.weierstrassP t) ((a ^ 2)⁻¹)) :
    Red V (L.weierstrassP (z + t) / L.weierstrassP t) (((a + 1) ^ 2)⁻¹) := by
  have hx0 : L.weierstrassP t ≠ 0 := by intro he; simp [he] at hx
  have hf : (a ^ 2)⁻¹ - 1 = -((a - 1) * (a + 1)) / a ^ 2 := by field_simp; ring
  have hd : (a ^ 2)⁻¹ - 1 ≠ 0 := hf.symm ▸
    div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hm hp)) (pow_ne_zero _ ha)
  have hne : L.weierstrassP z ≠ L.weierstrassP t := by
    intro he
    have hv := (hcur.sub (Red.one V)).unit hd
    simp [he, div_self hx0] at hv
  have h4 := four_ne h
  have hu := Red.scaled hx h.g₂ (by decide : 2 ≠ 0)
  have hv := Red.scaled hx h.g₃ (by decide : 3 ≠ 0)
  have hnum := (((Red.two V).mul (hcur.add (Red.one V))).mul
    (hcur.sub (hu.div (Red.four V) h4))).sub hv
  have hden := (hcur.sub (Red.one V)).pow 2
  have hh := (hnum.div hden (pow_ne_zero _ hd)).sub hprev
  rw [chord_ratio hz ht hx0 hne]
  simp only [zero_div, sub_zero, hf] at hh
  convert hh using 1
  field_simp
  ring

private lemma off {p : ℕ} [Fact p.Prime] {t : ℂ} (ht : t ∉ L.lattice)
    (hpt : (p : ℂ) * t ∈ L.lattice) {n : ℕ} (hn : 0 < n) (hnp : n < p) :
    (n : ℂ) * t ∉ L.lattice := by
  let q := QuotientAddGroup.mk' L.lattice.toAddSubgroup
  have hq (z : ℂ) : q z = 0 ↔ z ∈ L.lattice := QuotientAddGroup.eq_zero_iff z
  have ho : addOrderOf (q t) = p := addOrderOf_eq_prime
    (by rw [← map_nsmul, nsmul_eq_mul, hq]; exact hpt) (mt (hq t).mp ht)
  intro he
  apply Nat.not_dvd_of_pos_of_lt hn hnp
  rw [← ho, addOrderOf_dvd_iff_nsmul_eq_zero, ← map_nsmul, nsmul_eq_mul, hq]
  exact he

private lemma cast_ne {p n : ℕ} [CharP (ResidueField V) p] (hn : 0 < n) (hnp : n < p) :
    (n : ResidueField V) ≠ 0 :=
  mt (CharP.cast_eq_zero_iff _ p _).mp (Nat.not_dvd_of_pos_of_lt hn hnp)

end LargeMultiples

open LargeMultiples in
/-- Before the first multiple divisible by the residue characteristic, the normalized
Weierstrass coordinates of a large point reduce to inverse squares. -/
theorem GoodCurve.large_multiple (h : GoodCurve V L) {p : ℕ} [Fact p.Prime]
    [CharP (ResidueField V) p] (hp : 3 < p) {t : ℂ} (ht : t ∉ L.lattice)
    (hpt : (p : ℂ) * t ∈ L.lattice) (hx : 1 < V.valuation (L.weierstrassP t))
    {n : ℕ} (hn : 0 < n) (hnp : n < p) :
    V.valuation (L.weierstrassP ((n : ℂ) * t) / L.weierstrassP t - ((n : ℂ) ^ 2)⁻¹) < 1 ∧
      1 < V.valuation (L.weierstrassP ((n : ℂ) * t)) := by
  have hx0 : L.weierstrassP t ≠ 0 := by intro he; simp [he] at hx
  have hred : Red V (L.weierstrassP ((n : ℂ) * t) / L.weierstrassP t)
      (((n : ResidueField V) ^ 2)⁻¹) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      match n with
      | 0 => omega
      | 1 => simpa only [Nat.cast_one, one_mul, div_self hx0, one_pow, inv_one] using Red.one V
      | 2 =>
        have h2 := off ht hpt (by decide : 0 < 2) (lt_trans (by decide : 2 < 3) hp)
        simpa only [Nat.cast_ofNat] using red_double h ht (by simpa only [Nat.cast_ofNat] using h2) hx
      | m + 3 =>
        have hm : (m + 2 : ℕ) - 1 = m + 1 := by omega
        have prev := ih (m + 1) (by omega) (by omega) (by omega)
        have cur := ih (m + 2) (by omega) (by omega) (by omega)
        have hminus : ((m + 2 : ℕ) : ResidueField V) - 1 = ((m + 1 : ℕ) : ResidueField V) := by
          rw [← hm, Nat.cast_sub (by omega), Nat.cast_one]
        have hplus (K : Type) [Semiring K] : ((m + 2 : ℕ) : K) + 1 = ((m + 3 : ℕ) : K) :=
          (Nat.cast_succ (m + 2)).symm
        have hstep := red_step h (off ht hpt (n := m + 2) (by omega) (by omega)) ht hx
          (cast_ne (n := m + 2) (p := p) (by omega) (by omega))
          (by rw [hminus]; exact cast_ne (p := p) (by omega) (by omega))
          (by rw [hplus]; exact cast_ne hn hnp) (by
            rw [hminus, show ((m + 2 : ℕ) : ℂ) * t - t = ((m + 1 : ℕ) : ℂ) * t by
              rw [← hm, Nat.cast_sub (by omega), Nat.cast_one]; ring]
            exact prev) cur
        rw [show ((m + 2 : ℕ) : ℂ) * t + t = ((m + 3 : ℕ) : ℂ) * t by
          rw [← hplus, add_mul, one_mul], hplus] at hstep
        exact hstep
  have hn0 := pow_ne_zero 2 (cast_ne (V := V) hn hnp)
  constructor
  · have hh := hred.sub (((Red.nat V n).pow 2).inv hn0)
    rw [sub_self] at hh
    exact hh.small
  · have hv := hred.unit (inv_ne_zero hn0)
    rw [← div_mul_cancel₀ (L.weierstrassP ((n : ℂ) * t)) hx0, map_mul, hv, one_mul]
    exact hx

end TorsionFields.Combined
