import Research.ChartJet
import Mathlib.Algebra.CharP.Quotient
import Mathlib.RingTheory.MvPowerSeries.Expand

namespace TorsionFields.Rigidity.Chart

open MvPowerSeries

variable {ι R : Type*} [CommRing R] {p : ℕ} {σ : R →+* R} {F : ι → MvPowerSeries ι R}

/-- A semilinear Frobenius lift, in coordinates in which its tangent map is `p I`.
The reduction is modulo `(p)`, not merely modulo the maximal ideal. -/
structure Lift (p : ℕ) (σ : R →+* R) (F : ι → MvPowerSeries ι R) : Prop extends Tangent p F where
  scalars : ∀ a, (p : R) ∣ σ a - a ^ p
  coordinates : ∀ i d, (p : R) ∣ coeff d (F i - X i ^ p)

/-- In characteristic `p`, substituting `Xᵢ^p` after applying Frobenius to the
coefficients gives the `p`-th power, for arbitrary formal series. -/
theorem map_defect_eq_zero {S : Type*} [CommRing S] [ExpChar S p] (q : R →+* S)
    (hσ : ∀ a, q (σ a) = q a ^ p) (hF : HasSubst F)
    (hq : ∀ i, (F i).map q = X i ^ p) (f : MvPowerSeries ι R) :
    (defect p σ F f).map q = 0 := by
  have hmap : (f.map σ).map q = (f.map q).map (frobenius S p) := by
    ext d
    simp only [coeff_map, hσ, frobenius_def]
  have hp := expChar_ne_zero S p
  rw [defect, map_sub, map_subst hF, hmap, funext hq,
    ← substAlgHom_apply (HasSubst.X_pow hp), ← expand, ← map_expand p hp,
    map_sub, map_pow, map_add, map_one, ← map_frobenius_expand p hp, map_add, map_one,
    map_add, map_one, add_sub_cancel_left, sub_self]
  exact hp

variable [Finite ι]

/-- The error is always coefficientwise divisible by `p`, even before any
lower-degree equations have been solved. -/
theorem Lift.dvd_coeff_defect [Fact p.Prime] (L : Lift p σ F)
    (f : MvPowerSeries ι R) (d : ι →₀ ℕ) : (p : R) ∣ coeff d (defect p σ F f) := by
  by_cases hu : IsUnit (p : R)
  · exact hu.dvd
  let I := Ideal.span {(p : R)}
  let q := Ideal.Quotient.mk I
  let : CharP (R ⧸ I) p := CharP.quotient R p hu
  have zero (x : R) : q x = 0 ↔ (p : R) ∣ x :=
    Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  have hσ (a : R) : q (σ a) = q a ^ p := by
    rw [← map_pow, ← sub_eq_zero, ← map_sub]
    exact (zero _).mpr (L.scalars a)
  have hq (i : ι) : (F i).map q = X i ^ p := by
    have h : (F i - X i ^ p).map q = 0 := by
      ext e
      rw [coeff_map, (zero _).mpr (L.coordinates i e), map_zero]
    rwa [map_sub, map_pow, map_X, sub_eq_zero] at h
  rw [← zero, ← coeff_map, map_defect_eq_zero q hσ
    (hasSubst_of_constantCoeff_zero L.constant) hq, map_zero]

end TorsionFields.Rigidity.Chart
