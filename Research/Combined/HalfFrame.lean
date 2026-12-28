import Research.Combined.CMBase

noncomputable section
namespace TorsionFields.Combined
open Hilbert12 Hilbert12.CM Hilbert12.BenchmarkTorsionGrid

variable {L M : PeriodPair} {a b c : ℂ}

private lemma Half.eq_iff (ha : Half L a) (hb : Half L b) :
    L.weierstrassP a = L.weierstrassP b ↔ a - b ∈ L.lattice := by
  rw [weierstrassP_eq_iff_sub_or_add_mem_lattice L ha.1 hb.1]
  refine ⟨fun h => h.elim id fun hsum => ?_, Or.inl⟩
  rw [show a - b = a + b - 2 * b by ring]
  exact L.lattice.sub_mem hsum hb.2

/-- The nonzero classes on the grid of denominator two form a frame. -/
lemma exists_frame (L : PeriodPair) : ∃ a b c, Frame L a b c := by
  have grid := gridPoint_sub_mem_lattice_iff L (by decide : 2 ≠ (0 : ℕ))
  have half (i : Fin 2 × Fin 2) (hi : i ≠ (0, 0)) : Half L (gridPoint L 2 i) := by
    constructor
    · intro hm
      apply hi
      apply (grid i (0, 0)).mp
      rwa [show gridPoint L 2 (0, 0) = 0 by simp [gridPoint], sub_zero]
    · refine PeriodPair.mem_lattice.mpr ⟨i.1.val, i.2.val, ?_⟩
      rw [gridPoint]
      push_cast
      ring
  have ha := half (1, 0) (by decide)
  have hb := half (0, 1) (by decide)
  have hc := half (1, 1) (by decide)
  refine ⟨_, _, _, ha, hb, hc, ?_, ?_, ?_⟩
  · rw [Ne, ha.eq_iff hb, grid]; decide
  · rw [Ne, ha.eq_iff hc, grid]; decide
  · rw [Ne, hb.eq_iff hc, grid]; decide

/-- Passing to an overlattice whose quotient has no two-torsion preserves the frame. -/
lemma Frame.lift (h : Frame L a b c) (hle : L.lattice ≤ M.lattice)
    (h2 : ∀ z : ℂ, z ∈ M.lattice → 2 * z ∈ L.lattice → z ∈ L.lattice) :
    Frame M a b c := by
  have half {u : ℂ} (hu : Half L u) : Half M u :=
    ⟨fun hm => hu.1 (h2 u hm hu.2), hle hu.2⟩
  have sep {u v : ℂ} (hu : Half L u) (hv : Half L v)
      (hne : L.weierstrassP u ≠ L.weierstrassP v) : M.weierstrassP u ≠ M.weierstrassP v := by
    intro he
    apply hne
    apply (hu.eq_iff hv).mpr
    apply h2 _ (((half hu).eq_iff (half hv)).mp he)
    rw [mul_sub]
    exact L.lattice.sub_mem hu.2 hv.2
  exact ⟨half h.ha, half h.hb, half h.hc, sep h.ha h.hb h.ab, sep h.ha h.hc h.ac,
    sep h.hb h.hc h.bc⟩

private lemma Half.root (ha : Half L a) :
    4 * L.weierstrassP a ^ 3 - L.g₂ * L.weierstrassP a - L.g₃ = 0 := by
  rw [← L.derivWeierstrassP_sq a ha.1, derivWeierstrassP_zero_at_half_period L ha.2,
    zero_pow (by decide : 2 ≠ 0)]

private lemma Half.pair (ha : Half L a) (hb : Half L b)
    (hne : L.weierstrassP a ≠ L.weierstrassP b) :
    L.g₂ = 4 * (L.weierstrassP a ^ 2 + L.weierstrassP a * L.weierstrassP b +
      L.weierstrassP b ^ 2) := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
  linear_combination hb.root - ha.root

lemma Frame.sum (h : Frame L a b c) :
    L.weierstrassP a + L.weierstrassP b + L.weierstrassP c = 0 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr h.bc)
  linear_combination (h.ha.pair h.hc h.ac - h.ha.pair h.hb h.ab) / 4

lemma Frame.g₂ (h : Frame L a b c) :
    L.g₂ = -4 * (L.weierstrassP a * L.weierstrassP b + L.weierstrassP a * L.weierstrassP c +
      L.weierstrassP b * L.weierstrassP c) := by
  linear_combination h.ha.pair h.hb h.ab + 4 * (L.weierstrassP a + L.weierstrassP b) * h.sum

lemma Frame.g₃ (h : Frame L a b c) :
    L.g₃ = 4 * L.weierstrassP a * L.weierstrassP b * L.weierstrassP c := by
  linear_combination -h.ha.root - L.weierstrassP a * h.g₂ + 4 * L.weierstrassP a ^ 2 * h.sum

/-- Translation by the middle half-period interchanges the other two branch values. -/
lemma Frame.shift (h : Frame L a b c) {z : ℂ} (hz : z ∉ L.lattice)
    (hne : L.weierstrassP z ≠ L.weierstrassP b) :
    (L.weierstrassP (b + z) - L.weierstrassP a) * (L.weierstrassP z - L.weierstrassP b) =
      (L.weierstrassP b - L.weierstrassP a) * (L.weierstrassP z - L.weierstrassP c) := by
  have hzb : z + b ∉ L.lattice := fun hm =>
    hne ((weierstrassP_eq_iff_sub_or_add_mem_lattice L hz h.hb.1).mpr (.inr hm))
  have hp := weierstrassP_half_period_product L h.hb.1 h.hb.2 hz hzb
  rw [add_comm b z]
  linear_combination hp - h.g₂ / 4 + 2 * L.weierstrassP b * h.sum

end TorsionFields.Combined
