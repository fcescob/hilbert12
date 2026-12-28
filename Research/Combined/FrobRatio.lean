import Research.Combined.EllipticNorm
import Research.Combined.HalfFrame
import Research.Combined.LargeShift

noncomputable section
namespace TorsionFields.Combined
open IsLocalRing

variable {V : ValuationSubring ℂ} {L M : PeriodPair} {a b c : ℂ}

namespace FrobRatio

private lemma error_iff (x y : V) :
    V.valuation (V.subtype x - V.subtype y) < 1 ↔ residue V x = residue V y := by
  rw [← sub_eq_zero, ← map_sub (residue V), residue_eq_zero_iff, V.valuation_lt_one_iff]
  rfl

private lemma integral {x y : ℂ} (h : V.valuation (x - y) < 1) (hy : V.valuation y ≤ 1) :
    x ∈ V := by
  rw [← sub_add_cancel x y]
  exact V.mem_of_valuation_le_one _ (V.valuation.map_add_le h.le hy)

variable {p : ℕ} [Fact p.Prime] [CharP (ResidueField V) p] {t : Fin p → ℂ}

/-- Each translate has the same reduction, so the norm reduces to a Frobenius difference. -/
private lemma norm_error (h : Reps L M t) (g : GoodCurve V L)
    (hbig : ∀ i ≠ 0, 1 < V.valuation (L.weierstrassP (t i)))
    (ha : V.valuation (L.weierstrassP a) ≤ 1) {z : ℂ} (hz : z ∉ M.lattice)
    (hx : V.valuation (L.weierstrassP z) ≤ 1) :
    V.valuation ((∏ i, (L.weierstrassP (z + t i) - L.weierstrassP a)) -
      (L.weierstrassP z ^ p - L.weierstrassP a ^ p)) < 1 := by
  have herr (i : Fin p) : V.valuation (L.weierstrassP (z + t i) - L.weierstrassP z) < 1 := by
    by_cases hi : i = 0
    · simp [hi, h.zero]
    exact g.shift_error (fun hm => hz (h.le hm)) (h.off hi) hx (hbig i hi)
  let u (i : Fin p) : V := ⟨_, integral (herr i) hx⟩
  let x : V := ⟨_, V.mem_of_valuation_le_one _ hx⟩
  let y : V := ⟨_, V.mem_of_valuation_le_one _ ha⟩
  have hu (i : Fin p) : residue V (u i) = residue V x := (error_iff (u i) x).mp (herr i)
  have he : residue V (∏ i, (u i - y)) = residue V (x ^ p - y ^ p) := by
    simp only [map_prod, map_sub, hu, Finset.prod_const, Finset.card_univ, Fintype.card_fin, map_pow]
    exact map_sub (frobenius (ResidueField V) p) _ _
  simpa only [map_prod, map_sub, map_pow] using! (error_iff _ _).mpr he

private lemma sum_error (p : ℕ) [Fact p.Prime] [CharP (ResidueField V) p]
    (fr : Frame L a b c) (ha : V.valuation (L.weierstrassP a) ≤ 1)
    (hb : V.valuation (L.weierstrassP b) ≤ 1) (hc : V.valuation (L.weierstrassP c) ≤ 1) :
    V.valuation (L.weierstrassP a ^ p + L.weierstrassP b ^ p + L.weierstrassP c ^ p) < 1 := by
  let x : V := ⟨_, V.mem_of_valuation_le_one _ ha⟩
  let y : V := ⟨_, V.mem_of_valuation_le_one _ hb⟩
  let z : V := ⟨_, V.mem_of_valuation_le_one _ hc⟩
  have hs : x + y + z = 0 := Subtype.ext fr.sum
  have he : residue V (x ^ p + y ^ p + z ^ p) = 0 := by
    have h := congrArg (frobenius (ResidueField V) p) (congrArg (residue V) hs)
    simpa only [map_add, map_zero, map_pow, frobenius_def] using h
  exact (V.valuation_lt_one_iff _).mp ((residue_eq_zero_iff _).mp he)

private lemma frob_iff (p : ℕ) [Fact p.Prime] [CharP (ResidueField V) p] (x y : V) :
    V.valuation (V.subtype x - V.subtype y ^ p) < 1 ↔
      residue V x = frobenius (ResidueField V) p (residue V y) := by
  rw [← map_pow, error_iff, map_pow, frobenius_def]

/-- Transfer the three coordinate congruences to the symmetric expressions for the invariants. -/
private lemma invariants (fr : Frame L a b c) (fs : Frame M a b c) {d : ℂ}
    (ha : V.valuation (L.weierstrassP a) ≤ 1) (hb : V.valuation (L.weierstrassP b) ≤ 1)
    (hc : V.valuation (L.weierstrassP c) ≤ 1)
    (he : ∀ z ∉ M.lattice, V.valuation (L.weierstrassP z) ≤ 1 →
      V.valuation (d * M.weierstrassP z - L.weierstrassP z ^ p) < 1) :
    V.valuation (d ^ 2 * M.g₂ - L.g₂ ^ p) < 1 ∧ V.valuation (d ^ 3 * M.g₃ - L.g₃ ^ p) < 1 := by
  have lift (z : ℂ) (hz : z ∉ M.lattice) (hx : V.valuation (L.weierstrassP z) ≤ 1) :
      ∃ u v : V, V.subtype u = d * M.weierstrassP z ∧ V.subtype v = L.weierstrassP z ∧
        residue V u = frobenius (ResidueField V) p (residue V v) := by
    have hp : V.valuation (L.weierstrassP z ^ p) ≤ 1 := by
      rw [map_pow]; exact pow_le_one₀ zero_le hx
    refine ⟨⟨_, integral (he z hz hx) hp⟩, ⟨_, V.mem_of_valuation_le_one _ hx⟩, rfl, rfl, ?_⟩
    exact (frob_iff p _ _).mp (he z hz hx)
  obtain ⟨x, X, hx, hX, ex⟩ := lift a fs.ha.1 ha
  obtain ⟨y, Y, hy, hY, ey⟩ := lift b fs.hb.1 hb
  obtain ⟨z, Z, hz, hZ, ez⟩ := lift c fs.hc.1 hc
  constructor
  · have h := (frob_iff p (-4 * (x * y + x * z + y * z)) (-4 * (X * Y + X * Z + Y * Z))).mpr
      (by simp only [map_neg, map_ofNat, map_add, map_mul, ex, ey, ez])
    rw [fs.g₂, fr.g₂]
    simp only [map_neg, map_ofNat, map_add, map_mul, hx, hy, hz, hX, hY, hZ] at h
    convert h using 2
    ring
  · have h := (frob_iff p (4 * x * y * z) (4 * X * Y * Z)).mpr
      (by simp only [map_ofNat, map_mul, ex, ey, ez])
    rw [fs.g₃, fr.g₃]
    simp only [map_ofNat, map_mul, hx, hy, hz, hX, hY, hZ] at h
    convert h using 2
    ring

end FrobRatio

open FrobRatio in
/-- The norm coefficient simultaneously scales the quotient's coordinates and its two
invariants to the Frobenius of the original curve modulo the valuation ideal. -/
theorem Reps.frobRatio {p : ℕ} [Fact p.Prime] [CharP (ResidueField V) p] {t : Fin p → ℂ}
    (h : Reps L M t) (g : GoodCurve V L)
    (hbig : ∀ i ≠ 0, 1 < V.valuation (L.weierstrassP (t i)))
    (fr : Frame L a b c) (fs : Frame M a b c)
    (ha : V.valuation (L.weierstrassP a) ≤ 1) (hb : V.valuation (L.weierstrassP b) ≤ 1)
    (hc : V.valuation (L.weierstrassP c) ≤ 1) :
    ∃ d : ℂ, d ≠ 0 ∧ V.valuation (d ^ 2 * M.g₂ - L.g₂ ^ p) < 1 ∧
      V.valuation (d ^ 3 * M.g₃ - L.g₃ ^ p) < 1 ∧ ∀ z ∉ M.lattice,
      V.valuation (L.weierstrassP z) ≤ 1 →
        V.valuation (d * M.weierstrassP z - L.weierstrassP z ^ p) < 1 := by
  let : DecidableEq (Fin p) := Classical.typeDecidableEq _
  let d := ∏ i ∈ Finset.univ.erase (0 : Fin p), (L.weierstrassP (t i) - L.weierstrassP a)
  have hd : d ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    exact sub_ne_zero.mpr fun he => (ha.trans_lt (hbig i (Finset.mem_erase.mp hi).1)).ne
      (congrArg V.valuation he.symm)
  let E (z : ℂ) := d * M.weierstrassP z - L.weierstrassP z ^ p
  have diff (z : ℂ) (hz : z ∉ M.lattice) (hx : V.valuation (L.weierstrassP z) ≤ 1) :
      V.valuation (E z - E a) < 1 := by
    have he := norm_error h g hbig ha hz hx
    rw [h.normLaw a z fs.ha.1 hz] at he
    change V.valuation ((M.weierstrassP z - M.weierstrassP a) * d - _) < 1 at he
    unfold E
    convert he using 2
    ring
  have ea : V.valuation (E a) < 1 := by
    have hsum : 3 * E a = 0 - (L.weierstrassP a ^ p + L.weierstrassP b ^ p +
        L.weierstrassP c ^ p) - ((E b - E a) + (E c - E a)) := by
      unfold E
      linear_combination d * fs.sum
    have e := V.valuation.map_sub_lt
      (V.valuation.map_sub_lt (by simp : V.valuation 0 < 1) (sum_error p fr ha hb hc))
      (V.valuation.map_add_lt (diff b fs.hb.1 hb) (diff c fs.hc.1 hc))
    rwa [← hsum, map_mul, g.three, one_mul] at e
  have he (z : ℂ) (hz : z ∉ M.lattice) (hx : V.valuation (L.weierstrassP z) ≤ 1) :
      V.valuation (E z) < 1 := by
    simpa only [sub_add_cancel] using V.valuation.map_add_lt (diff z hz hx) ea
  obtain ⟨h₂, h₃⟩ := invariants fr fs (d := d) (p := p) ha hb hc he
  exact ⟨d, hd, h₂, h₃, he⟩

end TorsionFields.Combined
