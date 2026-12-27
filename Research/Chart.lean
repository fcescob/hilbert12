import Research.ChartAdic
import Research.ChartFrobenius

/-! Ordinary formal coordinates for a Frobenius lift with tangent map `p I`.
The recursion is on total degree, with a separate adic limit for each coefficient. -/

namespace TorsionFields.Rigidity.Chart

open MvPowerSeries

noncomputable section

variable {ι R : Type*} [CommRing R]

/-- The subseries in degrees strictly lower than that of `d`. -/
def below (d : ι →₀ ℕ) (f : MvPowerSeries ι R) : MvPowerSeries ι R :=
  fun e => if e.degree < d.degree then coeff e f else 0

theorem coeff_below (d e : ι →₀ ℕ) (f : MvPowerSeries ι R) :
    coeff e (below d f) = if e.degree < d.degree then coeff e f else 0 := rfl

/-- A rule assigning each coefficient from the strictly lower degrees defines
one and only one full formal series. -/
theorem existsUnique_series (step : (ι →₀ ℕ) → MvPowerSeries ι R → R) :
    ∃! f : MvPowerSeries ι R, ∀ d, coeff d f = step d (below d f) := by
  let w : WellFounded (fun d e : ι →₀ ℕ => d.degree < e.degree) :=
    (measure (fun d : ι →₀ ℕ => d.degree)).wf
  let body (d : ι →₀ ℕ) (u : ∀ e : ι →₀ ℕ, e.degree < d.degree → R) :=
    step d (fun e => if h : e.degree < d.degree then u e h else 0)
  let f : MvPowerSeries ι R := w.fix (C := fun _ => R) body
  have hf (d) : coeff d f = step d (below d f) := by
    change w.fix (C := fun _ => R) body d = _
    rw [WellFounded.fix_eq]
    dsimp only [body]
    congr 1
  refine ⟨f, hf, ?_⟩
  intro g hg
  ext d
  apply w.induction d
  intro e ih
  rw [hg, hf]
  congr 1
  ext k
  rw [coeff_below, coeff_below]
  split
  · exact ih k ‹_›
  · rfl

variable {p : ℕ} {σ : R →+* R} {F : ι → MvPowerSeries ι R}

/-- The diagonal equation in degree at least two, before dividing by `p`. -/
theorem existsUnique_coefficient [IsAdicComplete (Ideal.span {(p : R)}) R]
    (reg : IsLeftRegular (p : R)) (σ : R →+* R) {n : ℕ} (hn : 2 ≤ n)
    {r : R} (hr : (p : R) ∣ r) :
    ∃! b : R, (p : R) * b - (p : R) ^ n * σ b = r := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  obtain ⟨s, rfl⟩ := hr
  have h (b : R) : (p : R) * b - (p : R) ^ (k + 2) * σ b = (p : R) * s ↔
      b - (p : R) ^ (k + 1) * σ b = s := by
    rw [pow_succ' _ (k + 1), mul_assoc, ← mul_sub]
    exact reg.eq_iff
  simp_rw [h]
  exact existsUnique_sub_mul_map p σ (dvd_pow_self _ (Nat.succ_ne_zero k)) s

private theorem low_iff (f : MvPowerSeries ι R) (j : ι) :
    (∀ d : ι →₀ ℕ, d.degree < 2 → coeff d f = coeff d (X j)) ↔
      constantCoeff f = 0 ∧ homogeneousComponent 1 f = X j := by
  classical
  constructor
  · intro h
    refine ⟨(h 0 (by simp)).trans (constantCoeff_X _), ?_⟩
    ext d
    rw [coeff_homogeneousComponent]
    split
    · exact h d (by omega)
    · rw [coeff_X, ite_eq_right]
      rintro rfl
      simp_all only [Finsupp.degree_single, not_true_eq_false]
  · rintro ⟨hf, hl⟩ d hd
    rcases (show d.degree = 0 ∨ d.degree = 1 by omega) with hz | ho
    · rw [(Finsupp.degree_eq_zero_iff d).mp hz, coeff_zero_eq_constantCoeff_apply,
        hf, coeff_zero_eq_constantCoeff_apply, constantCoeff_X]
    · rw [← hl, coeff_homogeneousComponent, ite_eq_left ho]

variable [Finite ι]

/-- The first two degrees of the conjugacy equation follow from normalization. -/
private theorem Tangent.low (hF : Tangent p F) (σ : R →+* R) {f : MvPowerSeries ι R}
    {j : ι} (hf : constantCoeff f = 0) (hl : homogeneousComponent 1 f = X j)
    (d : ι →₀ ℕ) (hd : d.degree < 2) : coeff d (defect p σ F f) = 0 := by
  classical
  have hz : defect p σ F 0 = 0 := by
    rw [defect, map_zero, ← substAlgHom_apply (hasSubst_of_constantCoeff_zero hF.constant),
      map_zero, add_zero, one_pow, sub_self, sub_zero]
  have diff := hF.coeff_defect_sub σ d hf (map_zero _) (by
    intro e he
    rw [(Finsupp.degree_eq_zero_iff e).mp (by omega), coeff_zero_eq_constantCoeff_apply,
      hf, map_zero])
  rw [hz, map_zero, sub_zero, sub_zero, (low_iff f j).mpr ⟨hf, hl⟩ d hd,
    coeff_X] at diff
  rw [diff]
  split
  · subst d; simp
  · simp

/-- Once a lower jet has been fixed, vanishing of the next error coefficient
is exactly the affine semilinear equation with that lower jet's error on the right. -/
theorem Tangent.coeff_defect_eq_zero_iff (hF : Tangent p F) (σ : R →+* R)
    (f : MvPowerSeries ι R) (hf : constantCoeff f = 0) (d : ι →₀ ℕ) :
    coeff d (defect p σ F f) = 0 ↔
      (p : R) * coeff d f - (p : R) ^ d.degree * σ (coeff d f) =
        coeff d (defect p σ F (below d f)) := by
  have hz : constantCoeff (below d f) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_below, coeff_zero_eq_constantCoeff_apply, hf,
      ite_self]
  have h := hF.coeff_defect_sub σ d hf hz (by
    intro e he; rw [coeff_below, ite_eq_left he])
  rw [coeff_below, ite_eq_right (lt_irrefl _), sub_zero] at h
  rw [← neg_sub, ← h, neg_sub]
  simp

/-- The normalized ordinary formal chart, one coordinate at a time. Both the
series and the identity are in `MvPowerSeries` over the original coefficient ring. -/
theorem Lift.existsUnique_chart [Fact p.Prime] [IsAdicComplete (Ideal.span {(p : R)}) R]
    (L : Lift p σ F) (reg : IsLeftRegular (p : R)) (j : ι) :
    ∃! f : MvPowerSeries ι R, constantCoeff f = 0 ∧ homogeneousComponent 1 f = X j ∧
      (f.map σ).subst F = (1 + f) ^ p - 1 := by
  let solve (d : ι →₀ ℕ) (hd : 2 ≤ d.degree) (g : MvPowerSeries ι R) :=
    existsUnique_coefficient reg σ hd (L.dvd_coeff_defect g d)
  let step (d : ι →₀ ℕ) (g : MvPowerSeries ι R) :=
    if hd : 2 ≤ d.degree then (solve d hd g).exists.choose else coeff d (X j)
  have high (f : MvPowerSeries ι R) (hf : constantCoeff f = 0) (d : ι →₀ ℕ)
      (hd : 2 ≤ d.degree) : coeff d (defect p σ F f) = 0 ↔ coeff d f = step d (below d f) := by
    rw [L.toTangent.coeff_defect_eq_zero_iff σ f hf d]
    dsimp only [step]
    rw [dite_eq_left hd]
    have h := (solve d hd (below d f)).exists.choose_spec
    exact ⟨fun h' => (solve d hd (below d f)).unique h' h, fun h' => h' ▸ h⟩
  apply (existsUnique_congr _).mpr (existsUnique_series step)
  intro f
  constructor
  · rintro ⟨hf, hl, heq⟩ d
    by_cases hd : 2 ≤ d.degree
    · apply (high f hf d hd).mp
      rw [defect, heq, sub_self, map_zero]
    · simpa only [step, dite_eq_right hd] using (low_iff f j).mpr ⟨hf, hl⟩ d (not_le.mp hd)
  · intro h
    obtain ⟨hf, hl⟩ := (low_iff f j).mp (by
      intro d hd
      simpa only [step, dite_eq_right (not_le.mpr hd)] using h d)
    refine ⟨hf, hl, sub_eq_zero.mp ?_⟩
    change defect p σ F f = 0
    ext d
    rw [map_zero]
    rcases lt_or_ge d.degree 2 with hd | hd
    · exact L.toTangent.low σ hf hl d hd
    · exact (high f hf d hd).mpr (h d)

end

end TorsionFields.Rigidity.Chart
