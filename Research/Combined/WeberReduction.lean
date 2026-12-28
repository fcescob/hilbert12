import Research.Combined.CMBase

noncomputable section
namespace TorsionFields.Combined
open Hilbert12 Hilbert12.CM IsLocalRing

section
variable {K : Type*} [Field K]

/-- Integral lifts whose reductions are related by Frobenius. -/
private def FrobPair (V : ValuationSubring K) (p : ℕ) [Fact p.Prime]
    [CharP (ResidueField V) p] (x y : K) : Prop :=
  ∃ a b : V, V.subtype a = x ∧ V.subtype b = y ∧
    residue V a = frobenius (ResidueField V) p (residue V b)

namespace FrobPair
variable {V : ValuationSubring K} {p : ℕ} [Fact p.Prime] [CharP (ResidueField V) p]
    {x y u w s : K}

private lemma of_lt (hy : V.valuation y ≤ 1) (h : V.valuation (x - y ^ p) < 1) :
    FrobPair V p x y := by
  let b : V := ⟨y, V.mem_of_valuation_le_one _ hy⟩
  let c : V := ⟨x - y ^ p, V.mem_of_valuation_le_one _ h.le⟩
  have hc : residue V c = 0 := (residue_eq_zero_iff c).mpr ((V.valuation_lt_one_iff c).mpr h)
  refine ⟨c + b ^ p, b, ?_, rfl, ?_⟩
  · rw [map_add, map_pow]
    exact sub_add_cancel x (y ^ p)
  · rw [map_add, hc, zero_add, map_pow, frobenius_def]

private lemma lt (h : FrobPair V p x y) : V.valuation (x - y ^ p) < 1 := by
  obtain ⟨a, b, rfl, rfl, hab⟩ := h
  rw [← map_pow, ← map_sub]
  refine (V.valuation_lt_one_iff (a - b ^ p)).mp ((residue_eq_zero_iff _).mp ?_)
  rw [map_sub, map_pow, hab, frobenius_def, sub_self]

private lemma nat (V : ValuationSubring K) (p : ℕ) [Fact p.Prime]
    [CharP (ResidueField V) p] (n : ℕ) : FrobPair V p n n :=
  ⟨n, n, map_natCast _ _, map_natCast _ _, by rw [map_natCast, map_natCast]⟩

private lemma sub (h : FrobPair V p x y) (k : FrobPair V p u w) :
    FrobPair V p (x - u) (y - w) := by
  obtain ⟨a, b, rfl, rfl, hab⟩ := h
  obtain ⟨c, e, rfl, rfl, hce⟩ := k
  exact ⟨a - c, b - e, map_sub _ _ _, map_sub _ _ _, by simp only [map_sub, hab, hce]⟩

private lemma mul (h : FrobPair V p x y) (k : FrobPair V p u w) :
    FrobPair V p (x * u) (y * w) := by
  obtain ⟨a, b, rfl, rfl, hab⟩ := h
  obtain ⟨c, e, rfl, rfl, hce⟩ := k
  exact ⟨a * c, b * e, map_mul _ _ _, map_mul _ _ _, by simp only [map_mul, hab, hce]⟩

private lemma pow (h : FrobPair V p x y) (n : ℕ) : FrobPair V p (x ^ n) (y ^ n) := by
  obtain ⟨a, b, rfl, rfl, hab⟩ := h
  exact ⟨a ^ n, b ^ n, map_pow _ _ _, map_pow _ _ _, by simp only [map_pow, hab]⟩

private lemma inv (h : FrobPair V p x y) (hy : V.valuation y = 1) :
    FrobPair V p x⁻¹ y⁻¹ := by
  obtain ⟨a, b, rfl, rfl, hab⟩ := h
  have hb := (V.valuation_eq_one_iff b).mpr hy
  have ha : IsUnit a := by
    rw [← residue_ne_zero_iff_isUnit, hab, frobenius_def]
    exact pow_ne_zero p ((residue_ne_zero_iff_isUnit b).mpr hb)
  obtain ⟨a', rfl⟩ := ha
  obtain ⟨b', rfl⟩ := hb
  exact ⟨↑a'⁻¹, ↑b'⁻¹, map_units_inv _ _, map_units_inv _ _, by
    rw [map_units_inv, map_units_inv, map_inv₀, hab]⟩

/-- Only the *scaled* denominator must reduce to a unit on the left. -/
private lemma div_scaled (h : FrobPair V p (s * x) y) (k : FrobPair V p (s * u) w)
    (hs : s ≠ 0) (hw : V.valuation w = 1) : FrobPair V p (x / u) (y / w) := by
  simpa only [← div_eq_mul_inv, mul_div_mul_left _ _ hs] using h.mul (k.inv hw)

end FrobPair
end

variable {V : ValuationSubring ℂ} {p : ℕ} [Fact p.Prime] [CharP (ResidueField V) p]
    {L M : PeriodPair} {d : ℂ}

private lemma FrobPair.disc (h₂ : FrobPair V p (d ^ 2 * M.g₂) L.g₂)
    (h₃ : FrobPair V p (d ^ 3 * M.g₃) L.g₃) :
    FrobPair V p (d ^ 6 * latticeDiscriminant M) (latticeDiscriminant L) := by
  have h27 : FrobPair V p 27 27 := by simpa only [Nat.cast_ofNat] using FrobPair.nat V p 27
  unfold latticeDiscriminant
  convert! (h₂.pow 3).sub (h27.mul (h₃.pow 2)) using 1
  ring

/-- The arithmetic Frobenius congruence for the singular modulus is insensitive to
    a change of differential on the target. -/
theorem GoodCurve.jInvariant_frobenius (hL : GoodCurve V L) (hd : d ≠ 0)
    (h₂ : V.valuation (d ^ 2 * M.g₂ - L.g₂ ^ p) < 1)
    (h₃ : V.valuation (d ^ 3 * M.g₃ - L.g₃ ^ p) < 1) :
    V.valuation (jInvariant M - jInvariant L ^ p) < 1 := by
  have a := FrobPair.of_lt hL.g₂ h₂
  have b := FrobPair.of_lt hL.g₃ h₃
  have c : FrobPair V p 1728 1728 := by simpa only [Nat.cast_ofNat] using FrobPair.nat V p 1728
  unfold jInvariant
  apply FrobPair.lt
  refine FrobPair.div_scaled ?_ (a.disc b) (pow_ne_zero 6 hd) hL.disc
  convert! c.mul (a.pow 3) using 1
  ring

/-- All three Weber expressions reduce simultaneously, including at the exceptional
    moduli. Each numerator has the same weight as the discriminant. -/
theorem GoodCurve.weberBranches_frobenius (hL : GoodCurve V L) (hd : d ≠ 0)
    (h₂ : V.valuation (d ^ 2 * M.g₂ - L.g₂ ^ p) < 1)
    (h₃ : V.valuation (d ^ 3 * M.g₃ - L.g₃ ^ p) < 1) (z : ℂ)
    (hz : V.valuation (L.weierstrassP z) ≤ 1)
    (hx : V.valuation (d * M.weierstrassP z - L.weierstrassP z ^ p) < 1) :
    ∀ i : Fin 3, V.valuation (weberBranches M z i - weberBranches L z i ^ p) < 1 := by
  have a := FrobPair.of_lt hL.g₂ h₂
  have b := FrobPair.of_lt hL.g₃ h₃
  have x := FrobPair.of_lt hz hx
  intro i
  apply FrobPair.lt
  fin_cases i <;> simp only [weberBranches, div_mul_eq_mul_div] <;>
    refine FrobPair.div_scaled ?_ (a.disc b) (pow_ne_zero 6 hd) hL.disc
  · convert! (a.mul b).mul x using 1
    ring
  · convert! (a.pow 2).mul (x.pow 2) using 1
    ring
  · convert! b.mul (x.pow 3) using 1
    ring

end TorsionFields.Combined
