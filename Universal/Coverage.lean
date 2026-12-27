import Universal.Transfer
import Universal.CoordinateCoding
import Universal.Denominator
import Universal.DyadicRounding
import Universal.GridAssembly
import Universal.Reciprocal

/-! Sections 4–5: the full signed coverage result for the specified grid. -/

noncomputable section
namespace TorsionFields
open Filter IntermediateField
open scoped Classical IsMulCommutative

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {x : K}

/-- Small representatives for every sufficiently fine grid, not a subsequence. -/
theorem small_representatives (hgen : ℚ⟮x⟯ = ⊤) (m : ℕ) (hm : 2 ≤ m)
    (U : Polynomial K) (hU : Scalable x m U) : Represented x m U := by
  obtain ⟨D,hD⟩ := exists_clears hgen
  have ht := reciprocal_table hm hU
  have ha := adjusted_of_table hm hD.1 ht (DivisionFrobenius.Rounding.rounding_vector K)
  exact represented_of_adjusted hm hD.1 ha (fun _ => coded_of_small hgen hD m)

theorem coverage (hgen : ℚ⟮x⟯ = ⊤) (hx : ‖algebraMap K ℂ x‖ < 1) : Coverage x := by
  intro L hfd hab hL
  let e : (Gal(L/K) →* ℂ) ≃ AddChar (Additive Gal(L/K)) ℂ :=
    (AddChar.toMonoidHomEquiv (A := Additive Gal(L/K)) (M := ℂ)).symm
  have : Finite (Gal(L/K) →* ℂ) := Finite.of_injective _ e.injective
  unfold Covered
  refine eventually_all.mpr fun χ => ?_
  exact occurs_of_supplied (Transfer.supplies hL χ) (small_representatives hgen) hx

#print axioms coverage
end TorsionFields
