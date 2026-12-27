import Research.Geometry.CMCompareTorsion
import Research.Geometry.CMAbsoluteFrob

/-! From a single arithmetic Frobenius on the algebraic elements to the
congruence needed on a particular field of division points. -/
noncomputable section
namespace TorsionFields.Geometry.CMModel
open NumberField IsLocalRing

variable {K : Type} [Field K] [Algebra K ℂ] {v : Place K} {V : ValuationSubring ℂ}
  {γ : Gal(ℂ/K)}

/-- This restriction works for any embedding and does not require `D/K` to
be normal or even a specified extension of `K`. -/
theorem AbsoluteFrobAt.isFrobeniusOn (hγ : AbsoluteFrobAt v V γ)
    {D : Type} [Field D] [NumberField D] (ι : D →+* ℂ) :
    IsFrobeniusOn V (norm v) ι γ.toRingHom := by
  intro a ha
  let x : V := ⟨ι a, ha⟩
  have alg : IsAlgebraic ℚ (x : ℂ) :=
    (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) a).algHom ι.toRatAlgHom
  obtain ⟨y, hy, hr⟩ := hγ x alg
  rw [← map_pow, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff, V.valuation_lt_one_iff] at hr
  change V.valuation ((y : ℂ) - (x : ℂ) ^ norm v) < 1 at hr
  rw [hy] at hr
  exact hr

#print axioms AbsoluteFrobAt.isFrobeniusOn
end TorsionFields.Geometry.CMModel
