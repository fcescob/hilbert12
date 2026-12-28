import Research.Combined.EllipticNorm
import Research.Combined.HalfFrame

noncomputable section
namespace TorsionFields.Combined
open Hilbert12 Hilbert12.CM Hilbert12.BenchmarkTorsionGrid
open scoped Classical

variable {V : ValuationSubring ℂ} {L M : PeriodPair} {a b c : ℂ}

lemma GoodCurve.half_integral (h : GoodCurve V L) (ha : Half L a) :
    V.valuation (L.weierstrassP a) ≤ 1 := by
  let v := V.valuation
  have he : 4 * L.weierstrassP a ^ 3 = L.g₂ * L.weierstrassP a + L.g₃ := by
    have hd := L.derivWeierstrassP_sq a ha.1
    rw [derivWeierstrassP_zero_at_half_period L ha.2, zero_pow (by decide : 2 ≠ 0)] at hd
    linear_combination -hd
  by_contra! hbig
  have hmul : v (L.g₂ * L.weierstrassP a) ≤ v (L.weierstrassP a) := by
    rw [map_mul]
    exact mul_le_of_le_one_left zero_le h.g₂
  have hle := v.map_add_le hmul (h.g₃.trans hbig.le)
  rw [← he, map_mul, show (4 : ℂ) = 2 ^ 2 by norm_num, map_pow, h.two, one_pow,
    one_mul, map_pow] at hle
  exact (lt_self_pow₀ hbig (by decide : 1 < 3)).not_ge hle

/-- The discriminant forces the three integral branch values to stay distinct. -/
lemma GoodCurve.frame_unit (h : GoodCurve V L) (fr : Frame L a b c) :
    V.valuation (L.weierstrassP a - L.weierstrassP b) = 1 := by
  let v := V.valuation
  let x := L.weierstrassP
  have hd : latticeDiscriminant L =
      (2 ^ 2 * ((x a - x b) * ((x a - x c) * (x b - x c)))) ^ 2 := by
    have hc : L.weierstrassP c = -(L.weierstrassP a + L.weierstrassP b) :=
      eq_neg_of_add_eq_zero_right fr.sum
    dsimp only [x]
    rw [latticeDiscriminant, fr.g₂, fr.g₃, hc]
    ring
  have ha := h.half_integral fr.ha
  have hb := h.half_integral fr.hb
  have hc := h.half_integral fr.hc
  have hab := v.map_sub_le ha hb
  have hle : v ((x a - x b) * ((x a - x c) * (x b - x c))) ≤ v (x a - x b) := by
    rw [map_mul, map_mul]
    exact mul_le_of_le_one_right zero_le
      ((mul_le_of_le_one_right zero_le (v.map_sub_le hb hc)).trans (v.map_sub_le ha hc))
  have hv := h.disc
  rw [hd, map_pow, map_mul, map_pow, h.two, one_pow, one_mul, sq] at hv
  exact le_antisymm hab (hv.ge.trans
    ((mul_le_of_le_one_right zero_le (hle.trans hab)).trans hle))

private lemma grid_reps {p : ℕ} [NeZero p]
    (hM : ∀ z : ℂ, z ∈ M.lattice ↔ (p : ℂ) * z ∈ L.lattice) :
    Reps L M (gridPoint L p) := by
  have hp := NeZero.ne p
  refine ⟨?_, ?_, ?_, fun i j => (gridPoint_sub_mem_lattice_iff L hp i j).mp, ?_⟩
  · intro z hz
    rw [hM, ← nsmul_eq_mul]
    exact L.lattice.nsmul_mem hz p
  · simp [gridPoint]
  · intro i
    rw [hM, gridPoint, mul_div_cancel₀ _ (by exact_mod_cast hp : (p : ℂ) ≠ 0)]
    exact PeriodPair.mem_lattice.mpr ⟨i.1.val, i.2.val, by push_cast; rfl⟩
  · intro z hz
    obtain ⟨i, u, rfl⟩ := exists_gridPoint_add_period L hp ((hM z).mp hz)
    exact ⟨i, by simp⟩

variable {ι : Type} [Fintype ι] [Zero ι] {t : ι → ℂ}

private def halfProduct (L : PeriodPair) (t : ι → ℂ) (a : ℂ) : ℂ :=
  ∏ i ∈ Finset.univ.erase (0 : ι), (L.weierstrassP (t i) - L.weierstrassP a)

/-- If all kernel points were integral, translation by `b` would strictly decrease
   the valuation of the product when interchanging `a` and `c`. -/
private lemma halfProduct_lt (h : GoodCurve V L) (fr : Frame L a b c)
    (hr : Reps L M t) {p : ℕ} (hvp : V.valuation (p : ℂ) < 1)
    (half : ∀ {u}, Half L u → u ∉ M.lattice ∧
      M.weierstrassP u = (p : ℂ) ^ 2 * L.weierstrassP u)
    (hint : ∀ i, i ≠ 0 → V.valuation (L.weierstrassP (t i)) ≤ 1) :
    V.valuation (halfProduct L t c) < V.valuation (halfProduct L t a) := by
  let v := V.valuation
  let x := L.weierstrassP
  have hne {u : ℂ} (hu : Half L u) {i : ι} (hi : i ≠ 0) : x (t i) ≠ x u := by
    intro he
    apply (half hu).1
    rcases (weierstrassP_eq_iff_sub_or_add_mem_lattice L (hr.off hi) hu.1).mp he with hm | hm
    · simpa using M.lattice.sub_mem (hr.mem i) (hr.le hm)
    · simpa using M.lattice.sub_mem (hr.le hm) (hr.mem i)
  have ha : 0 < v (halfProduct L t a) := by
    apply v.pos_iff.mpr
    exact Finset.prod_ne_zero_iff.mpr fun _ hi =>
      sub_ne_zero.mpr (hne fr.ha (Finset.mem_erase.mp hi).1)
  have hb : v (halfProduct L t b) ≤ 1 := by
    rw [halfProduct, map_prod]
    exact Finset.prod_le_one₀ (fun _ _ => zero_le) fun i hi =>
      v.map_sub_le (hint i (Finset.mem_erase.mp hi).1) (h.half_integral fr.hb)
  have hn := hr.normLaw a b (half fr.ha).1 (half fr.hb).1
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : ι)), hr.zero, add_zero,
    (half fr.hb).2, (half fr.ha).2, ← mul_sub, mul_comm ((p : ℂ) ^ 2), mul_assoc] at hn
  have hn' := mul_left_cancel₀ (sub_ne_zero.mpr fr.ab.symm) hn
  have he : (∏ _i ∈ Finset.univ.erase (0 : ι), (x b - x a)) * halfProduct L t c =
      ((p : ℂ) ^ 2 * halfProduct L t b) * halfProduct L t a := by
    rw [mul_right_comm _ (halfProduct L t b), halfProduct, halfProduct, halfProduct, ← hn',
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    have hi' := (Finset.mem_erase.mp hi).1
    exact (fr.shift (hr.off hi') (hne fr.hb hi')).symm
  have hv := congrArg v he
  rw [Finset.prod_const, map_mul, map_pow, v.map_sub_swap, h.frame_unit fr, one_pow,
    one_mul, map_mul, map_mul, map_pow] at hv
  rw [hv, mul_lt_iff_lt_one_left ha]
  exact (mul_le_of_le_one_right zero_le hb).trans_lt (pow_lt_one₀ zero_le hvp (by decide))

/-- A good curve has a nonzero `p`-torsion point reducing to the origin. -/
theorem GoodCurve.exists_large_point (h : GoodCurve V L) {p : ℕ} (hp : p.Prime)
    (hp3 : 3 < p) (hvp : V.valuation (p : ℂ) < 1) :
    ∃ t : ℂ, t ∉ L.lattice ∧ (p : ℂ) * t ∈ L.lattice ∧ 1 < V.valuation (L.weierstrassP t) := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  let M := scalePeriodPair L (p : ℂ)⁻¹ (inv_ne_zero hpC)
  have hM (z : ℂ) : z ∈ M.lattice ↔ (p : ℂ) * z ∈ L.lattice := by
    change z ∈ (M.lattice : Set ℂ) ↔ _
    dsimp only [M]
    rw [lattice_scalePeriodPair]
    constructor
    · rintro ⟨u, hu, rfl⟩
      rwa [mul_inv_cancel_left₀ hpC]
    · exact fun hz => ⟨_, hz, inv_mul_cancel_left₀ hpC z⟩
  have half {u : ℂ} (hu : Half L u) : u ∉ M.lattice ∧
      M.weierstrassP u = (p : ℂ) ^ 2 * L.weierstrassP u := by
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
    have hmu : (p : ℂ) * u - u ∈ L.lattice := by
      rw [show (p : ℂ) * u - u = k • (2 * u) by rw [hk, nsmul_eq_mul]; push_cast; ring]
      exact L.lattice.nsmul_mem hu.2 k
    constructor
    · intro hm
      exact hu.1 (by simpa using L.lattice.sub_mem ((hM u).mp hm) hmu)
    · have he : L.weierstrassP ((p : ℂ) * u) = L.weierstrassP u := by
        simpa using L.weierstrassP_add_coe u ⟨_, hmu⟩
      have hx := weierstrass_homothety (a := (p : ℂ)⁻¹)
        (latticeScaleEquiv L _ (inv_ne_zero hpC)) (fun _ => rfl) ((p : ℂ) * u)
      rw [inv_mul_cancel_left₀ hpC, he, inv_pow, div_inv_eq_mul, mul_comm] at hx
      exact hx
  have hr := grid_reps hM
  by_contra! hsmall
  have hint := fun i hi => hsmall _ (hr.off (i := i) hi) ((hM _).mp (hr.mem i))
  obtain ⟨a, b, c, fr⟩ := exists_frame L
  have rev : Frame L c b a := ⟨fr.hc, fr.hb, fr.ha, fr.bc.symm, fr.ac.symm, fr.ab.symm⟩
  exact (halfProduct_lt h fr hr hvp half hint).not_ge (halfProduct_lt h rev hr hvp half hint).le

end TorsionFields.Combined
