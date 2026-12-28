import Research.Combined.CMBase

noncomputable section
namespace TorsionFields.Combined
open Hilbert12 Hilbert12.CM
open scoped Classical

/-- The j-invariant separates lattices up to homothety. -/
theorem j_separates (L M : PeriodPair) (hj : jInvariant L = jInvariant M) :
    ∃ u : ℂ, u ≠ 0 ∧ (M.lattice : Set ℂ) = (u * ·) '' (L.lattice : Set ℂ) := by
  obtain ⟨u, hu, h⟩ := exists_scale_lattice_eq_of_j_eq L M hj
  exact ⟨u, hu, by rw [← h, lattice_scalePeriodPair]⟩

/-- Lift the ratio of two coordinates with equal nth powers to a change of differential.
At the zero coordinate the identity suffices. -/
private lemma lift_coordinate_ratio {x y : ℂ} {n : ℕ} (hn : 0 < n) (h : x ^ n = y ^ n) :
    ∃ v : ℂ, v ≠ 0 ∧ v ^ (2 * n) = 1 ∧ x / v ^ 2 = y := by
  by_cases hy : y = 0
  · have hx : x = 0 := eq_zero_of_pow_eq_zero (h.trans (by rw [hy, zero_pow hn.ne']))
    exact ⟨1, one_ne_zero, one_pow _, by simp [hx, hy]⟩
  obtain ⟨v, hv₂⟩ := IsAlgClosed.exists_pow_nat_eq (x / y) (by decide : 0 < 2)
  have hvn : v ^ (2 * n) = 1 := by
    rw [pow_mul, hv₂, div_pow, h, div_self (pow_ne_zero _ hy)]
  have hv : v ≠ 0 := by
    intro hv
    rw [hv, zero_pow (by positivity)] at hvn
    exact zero_ne_one hvn
  refine ⟨v, hv, hvn, (div_eq_iff (pow_ne_zero 2 hv)).mpr ?_⟩
  rw [mul_comm, (eq_div_iff hy).mp hv₂]

/-- The extra square or cube in the Weber readout loses precisely a scaling
that fixes both coefficients of the Weierstrass equation. -/
private lemma weber_coordinate_scale (L : PeriodPair) (z w : ℂ) (he : weber L z = weber L w) :
    ∃ v : ℂ, v ≠ 0 ∧ L.g₂ / v ^ 4 = L.g₂ ∧ L.g₃ / v ^ 6 = L.g₃ ∧
      L.weierstrassP z / v ^ 2 = L.weierstrassP w := by
  have hD := latticeDiscriminant_ne_zero L
  by_cases h₃ : L.g₃ = 0
  · have h₂ : L.g₂ ≠ 0 := fun h => hD (by simp [latticeDiscriminant, h, h₃])
    simp only [weber, ite_eq_left h₃] at he
    have hp := mul_left_cancel₀ (div_ne_zero (pow_ne_zero 2 h₂) hD) he
    obtain ⟨v, hv, hv₄, hvp⟩ := lift_coordinate_ratio (by decide : 0 < 2) hp
    change v ^ 4 = 1 at hv₄
    exact ⟨v, hv, by rw [hv₄, div_one], by rw [h₃, zero_div], hvp⟩
  by_cases h₂ : L.g₂ = 0
  · simp only [weber, ite_eq_right h₃, ite_eq_left h₂] at he
    have hp := mul_left_cancel₀ (div_ne_zero h₃ hD) he
    obtain ⟨v, hv, hv₆, hvp⟩ := lift_coordinate_ratio (by decide : 0 < 3) hp
    change v ^ 6 = 1 at hv₆
    exact ⟨v, hv, by rw [h₂, zero_div], by rw [hv₆, div_one], hvp⟩
  simp only [weber, ite_eq_right h₃, ite_eq_right h₂] at he
  have hp := mul_left_cancel₀ (div_ne_zero (mul_ne_zero h₂ h₃) hD) he
  exact ⟨1, one_ne_zero, by simp, by simp, by simpa using hp⟩

private lemma weber_lattice_automorphism (L : PeriodPair) (z w : ℂ) (he : weber L z = weber L w) :
    ∃ v : ℂ, v ≠ 0 ∧ (L.lattice : Set ℂ) = (v * ·) '' (L.lattice : Set ℂ) ∧
      L.weierstrassP (v * z) = L.weierstrassP w := by
  obtain ⟨v, hv, h₂, h₃, hp⟩ := weber_coordinate_scale L z w he
  obtain ⟨hs₂, hs₃⟩ := invariants_homothety (latticeScaleEquiv L v hv) (fun _ => rfl)
  have hlat := lattice_eq_of_invariants (scalePeriodPair L v hv) L (hs₂.trans h₂) (hs₃.trans h₃)
  refine ⟨v, hv, by rw [← lattice_scalePeriodPair L v hv, hlat], ?_⟩
  rw [← periodPair_weierstrassP_eq_of_lattice_eq hlat (v * z),
    weierstrass_homothety (latticeScaleEquiv L v hv) (fun _ => rfl), hp]

/-- The j-invariant and Weber value separate pointed complex tori up to homothety. -/
theorem weber_separates (L M : PeriodPair) (z w : ℂ) (hz : z ∉ L.lattice) (hw : w ∉ M.lattice)
    (hj : jInvariant L = jInvariant M) (he : weber L z = weber M w) :
    ∃ u : ℂ, u ≠ 0 ∧ (M.lattice : Set ℂ) = (u * ·) '' (L.lattice : Set ℂ) ∧
      w - u * z ∈ M.lattice := by
  obtain ⟨a, ha, haM⟩ := j_separates L M hj
  have hlat : (scalePeriodPair L a ha).lattice = M.lattice :=
    SetLike.coe_injective ((lattice_scalePeriodPair L a ha).trans haM.symm)
  have he' : weber M (a * z) = weber M w := by
    rw [← weber_eq_of_lattice_eq hlat, weber_scalePeriodPair, weber_eq_of_lattice_eq hlat, he]
  obtain ⟨v, hv, hvM, hp⟩ := weber_lattice_automorphism M (a * z) w he'
  have hu := mul_ne_zero hv ha
  have huM : (M.lattice : Set ℂ) = (v * a * ·) '' (L.lattice : Set ℂ) := by
    calc
      (M.lattice : Set ℂ) = (v * ·) '' (M.lattice : Set ℂ) := hvM
      _ = _ := by rw [haM, Set.image_image]; simp only [mul_assoc]
  have huz : v * a * z ∉ M.lattice := by
    intro h
    change v * a * z ∈ (M.lattice : Set ℂ) at h
    rw [huM] at h
    obtain ⟨x, hx, hxz⟩ := h
    exact hz (mul_left_cancel₀ hu hxz ▸ hx)
  rw [← mul_assoc] at hp
  rcases (weierstrassP_eq_iff_sub_or_add_mem_lattice M hw huz).mp hp.symm with h | h
  · exact ⟨v * a, hu, huM, h⟩
  · refine ⟨-(v * a), neg_ne_zero.mpr hu, huM.trans ?_, by simpa using h⟩
    ext x
    constructor <;> rintro ⟨y, hy, rfl⟩ <;> exact ⟨-y, L.lattice.neg_mem hy, by simp⟩

end TorsionFields.Combined
