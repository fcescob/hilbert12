import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.MvPowerSeries.Substitution

namespace TorsionFields.Rigidity

namespace Chart

open MvPowerSeries

noncomputable section

variable {ι R : Type*} [CommRing R] {p : ℕ} {F : ι → MvPowerSeries ι R}

/-- The input endomorphism fixes the origin and has tangent map `p I`. -/
structure Tangent (p : ℕ) (F : ι → MvPowerSeries ι R) : Prop where
  constant : ∀ i, constantCoeff (F i) = 0
  linear : ∀ i, homogeneousComponent 1 (F i) = (p : R) • X i

/-- The lowest possible homogeneous component of `F^e` is precisely `p^|e| X^e`. -/
theorem Tangent.initial (hF : Tangent p F) (e : ι →₀ ℕ) :
    ↑e.degree ≤ (e.prod fun i n => F i ^ n).order ∧
    homogeneousComponent e.degree (e.prod fun i n => F i ^ n) =
      monomial e ((p : R) ^ e.degree) := by
  classical
  generalize he : e.degree = n
  induction n generalizing e with
  | zero =>
    rw [(Finsupp.degree_eq_zero_iff e).mp he]
    simp only [Finsupp.prod_zero_index, Nat.cast_zero, zero_le, pow_zero,
      monomial_zero_one, true_and]
    ext d
    by_cases h : d = 0 <;> simp [coeff_homogeneousComponent, Finsupp.degree_eq_zero_iff, coeff_one, h]
  | succ n ih =>
    have he' : e ≠ 0 := by intro h; simp [h] at he
    obtain ⟨i, hi⟩ := e.support_nonempty_iff.mpr he'
    obtain ⟨d, rfl⟩ := le_iff_exists_add'.mp
      (show Finsupp.single i 1 ≤ e by simpa [Nat.one_le_iff_ne_zero] using hi)
    simp only [map_add, Finsupp.degree_single, Nat.add_right_cancel_iff] at he
    obtain ⟨hd, hd'⟩ := ih d he
    have hi' : ↑(1 : ℕ) ≤ (F i).order := by
      rw [Nat.cast_one, one_le_order_iff_constCoeff_eq_zero, hF.constant]
    simp only [Finsupp.prod_add_index' (h := fun j k => F j ^ k) (fun _ => pow_zero _)
      (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (a := i) (h := fun j k => F j ^ k) (pow_zero _), pow_one]
    constructor
    · rw [Nat.cast_add]
      exact (add_le_add hd hi').trans le_order_mul
    · rw [homogeneousComponent_mul_of_le_order hd hi', hd', hF.linear, X_def,
        ← map_smul, smul_eq_mul, mul_one, monomial_mul_monomial, pow_succ]

variable [Finite ι]

/-- On the associated graded in degree `|d|`, substitution acts by `p^|d|`. -/
theorem Tangent.coeff_subst (hF : Tangent p F) (d : ι →₀ ℕ) (f : MvPowerSeries ι R)
    (hf : ∀ e : ι →₀ ℕ, e.degree < d.degree → coeff e f = 0) :
    coeff d (f.subst F) = (p : R) ^ d.degree * coeff d f := by
  rw [MvPowerSeries.coeff_subst (hasSubst_of_constantCoeff_zero hF.constant),
    finsum_eq_single _ d]
  · have h := congrArg (coeff d) (hF.initial d).2
    rw [coeff_homogeneousComponent, ite_eq_left rfl, coeff_monomial_same] at h
    rw [h, smul_eq_mul, mul_comm]
  intro e he
  rcases lt_trichotomy e.degree d.degree with h | h | h
  · rw [hf _ h, zero_smul]
  · have h' := congrArg (coeff d) (hF.initial e).2
    rw [coeff_homogeneousComponent, ite_eq_left h.symm, coeff_monomial_ne (Ne.symm he)] at h'
    rw [h', smul_zero]
  · rw [coeff_of_lt_order ((Nat.cast_lt.mpr h).trans_le (hF.initial e).1), smul_zero]

omit [Finite ι] in
private theorem coeff_mul_initial (d : ι →₀ ℕ) (f g : MvPowerSeries ι R)
    (hf : ∀ e : ι →₀ ℕ, e.degree < d.degree → coeff e f = 0) :
    coeff d (f * g) = coeff d f * constantCoeff g := by
  classical
  have hz : homogeneousComponent 0 g = C (constantCoeff g) := by
    ext e
    simp only [coeff_homogeneousComponent, Finsupp.degree_eq_zero_iff, coeff_C]
    split
    · subst e; rfl
    · rfl
  have h := congrArg (coeff d) (homogeneousComponent_mul_of_le_order (nat_le_order hf)
    (show ↑(0 : ℕ) ≤ g.order by simp))
  simpa only [add_zero, hz, coeff_mul_C, coeff_homogeneousComponent, ↓reduceIte] using h

/-- Error in one component of the formal conjugacy equation. -/
def defect (p : ℕ) (σ : R →+* R) (F : ι → MvPowerSeries ι R) (f : MvPowerSeries ι R) :
    MvPowerSeries ι R := (f.map σ).subst F - ((1 + f) ^ p - 1)

/-- The error is triangular in total degree, with a diagonal action even among
coefficients of the same degree. No terms above the specified jet enter this formula. -/
theorem Tangent.coeff_defect_sub (hF : Tangent p F) (σ : R →+* R) (d : ι →₀ ℕ)
    {f g : MvPowerSeries ι R} (hf : constantCoeff f = 0) (hg : constantCoeff g = 0)
    (hfg : ∀ e : ι →₀ ℕ, e.degree < d.degree → coeff e f = coeff e g) :
    coeff d (defect p σ F f) - coeff d (defect p σ F g) =
      (p : R) ^ d.degree * σ (coeff d f - coeff d g) - (p : R) * (coeff d f - coeff d g) := by
  have vanish (e : ι →₀ ℕ) (he : e.degree < d.degree) : coeff e (f - g) = 0 := by
    rw [map_sub, hfg e he, sub_self]
  have diff : defect p σ F f - defect p σ F g =
      ((f - g).map σ).subst F - ((1 + f) ^ p - (1 + g) ^ p) := by
    rw [map_sub, subst_sub (hasSubst_of_constantCoeff_zero hF.constant)]
    unfold defect
    abel
  rw [← map_sub, diff, map_sub, hF.coeff_subst d _ (by
    intro e he; rw [coeff_map, vanish _ he, map_zero]), coeff_map,
    ← (Commute.all (1 + f) (1 + g)).mul_geom_sum₂ p, add_sub_add_left_eq_sub,
    coeff_mul_initial _ _ _ vanish, map_sub]
  simp [map_sum, hf, hg, mul_comm]

end

end Chart

end TorsionFields.Rigidity
