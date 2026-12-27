import Mathlib.FieldTheory.IntermediateField.Algebraic

/-! Characters with finite rational span take values in a number field. -/
noncomputable section
namespace TorsionFields.Geometry.RankTest

open Submodule

variable {F A : Type*} [Field F] [CharZero F] [CommMonoid A] (χ : A →* Fˣ)
  (hf : Module.Finite ℚ (span ℚ (Set.range fun a => (χ a).val)))

include hf in
/-- The character values form a submonoid, so their span is already an algebra.
Finite dimensionality then makes it a field, even when the source has no inverses. -/
theorem exists_algebraic_character :
    ∃ (E : IntermediateField ℚ F) (_ : FiniteDimensional ℚ E) (φ : A →* Eˣ),
      ∀ a, (φ a).val.val = (χ a).val := by
  let c := (Units.coeHom F).comp χ
  let S := Algebra.adjoin ℚ (MonoidHom.mrange c : Set F)
  have hS : FiniteDimensional ℚ S := by
    rw [← Subalgebra.finiteDimensional_toSubmodule]
    unfold S
    rw [Algebra.adjoin_eq_span, Submonoid.closure_eq]
    exact hf
  let E := Algebra.IsAlgebraic.toIntermediateField S
  let v : A →* E := c.codRestrict E fun a =>
    Algebra.subset_adjoin (show c a ∈ MonoidHom.mrange c from ⟨a, rfl⟩)
  have hv (a : A) : v a ≠ 0 := fun h => (χ a).ne_zero (congrArg Subtype.val h)
  exact ⟨E, hS, Units.liftRight v (fun a => Units.mk0 _ (hv a)) (fun _ => rfl), fun _ => rfl⟩

include hf in
/-- Dividing a finite-span family by such a character keeps it inside the
product of its original span with the character field. -/
theorem finite_span_div (L : A → F) (hL : Module.Finite ℚ (span ℚ (Set.range L))) :
    Module.Finite ℚ (span ℚ (Set.range fun a => L a / (χ a).val)) := by
  obtain ⟨E, hE, φ, hφ⟩ := exists_algebraic_character χ hf
  have hQ : Module.Finite ℚ E.toSubalgebra.toSubmodule := hE
  let P := span ℚ (Set.range L) * E.toSubalgebra.toSubmodule
  have : Module.Finite ℚ P := Module.Finite.of_fg
    ((Module.Finite.iff_fg.mp hL).mul (Module.Finite.iff_fg.mp hQ))
  apply finiteDimensional_of_le (S₂ := P)
  apply span_le.mpr
  rintro _ ⟨a, rfl⟩
  change L a / (χ a).val ∈ P
  rw [div_eq_mul_inv, ← hφ a]
  exact mul_mem_mul (subset_span (Set.mem_range_self a)) (E.inv_mem (φ a).val.property)

#print axioms exists_algebraic_character
#print axioms finite_span_div
end TorsionFields.Geometry.RankTest
