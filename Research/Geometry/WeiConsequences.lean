import Research.Geometry.WeiCanonical
import Research.Geometry.WeiPullbackCore
import Research.Geometry.WeiTransfer
import Research.Geometry.Missing

/-! Wei's transfer field versus the larger compositum with the abelian
closure of the maximal real subfield. -/
noncomputable section
namespace TorsionFields.Geometry.Wei
open AlgebraicGeometry IntermediateField NumberField
open scoped Classical

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {L : IntermediateField K ℂ}

/-- The arithmetic comparison field is obtained from the greatest CM
subfield by taking compositum. The base need not be CM or Galois. -/
theorem comparison_has_cm (h : ∃ E : IntermediateField ℚ K, IsCMField E) :
    comparisonField K = adjoin K (field (evenField K) : Set ℂ) := by
  have : IsCMField (evenField K) := (evenField_isGreatest h).1
  rw [comparisonField_has_cm h,field_eq,allRows_adjoin]

/-- The field used in geometric containment, including the no-CM case. -/
theorem comparison_formula (K : Type) [Field K] [NumberField K] [Algebra K ℂ] :
    comparisonField K = if ∃ E : IntermediateField ℚ K, IsCMField E then
      adjoin K (field (evenField K) : Set ℂ) else adjoin K (KAb ℚ : Set ℂ) := by
  split
  · exact comparison_has_cm ‹_›
  · exact comparison_no_cm ‹_›

variable [IsCMField K]

theorem field_le_KAb (K : Type) [Field K] [NumberField K] [Algebra K ℂ] : field K ≤ KAb K := lift_le _

/-- One proper model realizes the transfer field, including the ramified primes. -/
theorem realized (K : Type) [Field K] [NumberField K] [Algebra K ℂ] [IsCMField K] :
    ∃ Y : Model K, IsProper Y.π ∧ 1 ≤ Y.dim ∧ Y.periodicField = field K ∧ Y.finiteField = field K := by
  rw [← comparisonField_eq]
  exact realizes_comparison_extension comparisonField_le_KAb le_rfl (FiniteOver.of_le le_rfl)

theorem geometric (K : Type) [Field K] [NumberField K] [Algebra K ℂ] [IsCMField K] :
    LambdaGeometric (field K) := by
  obtain ⟨Y,_,_,hp,_⟩ := realized K
  exact ⟨Y,hp.ge⟩

/-- There are finite geometric enlargements, but no infinite one. -/
theorem maximal (hL : L ≤ KAb K) : LambdaGeometric L ↔ FiniteOver L (field K) := by
  rw [geometric_iff_finiteOver hL,comparisonField_eq]

/-- Restriction to `K⁺ᵃᵇ` after transfer is squaring. The joint stabilizer
therefore has exponent dividing two, in contrast with the unbounded exponent
of the stabilizer of any geometrically admissible field in positive rank. -/
theorem joint_exponent_two (t : IdeleGroup K)
    (h : Fixes (recK K t) (field K ⊔ realAbelian K)) : recK K t ^ 2 = 1 :=
  joint_kernel_sq K fixes_field_iff t (h.mono le_sup_left) (h.mono le_sup_right)

theorem real_abelian_infinite (hd : 2 < Module.finrank ℚ K) :
    ¬ FiniteOver (field K ⊔ realAbelian K) (field K) := by
  have := Missing.infinite_units_of_cm K hd
  intro h
  have hf : FiniteOver (field K ⊔ realAbelian K) (rowFields (allRows K)) := by
    rwa [← field_eq]
  obtain ⟨u,hu,hn⟩ := unbounded_exponent (sup_le (field_le_KAb K) (realAbelian_le_KAb K)) hf
    (show 0 < 2 by decide)
  exact hn (joint_exponent_two u hu)

theorem not_geometric_real_abelian (hd : 2 < Module.finrank ℚ K) :
    ¬ LambdaGeometric (field K ⊔ realAbelian K) :=
  fun h => real_abelian_infinite hd
    ((maximal (sup_le (field_le_KAb K) (realAbelian_le_KAb K))).mp h)

/-- The same half-degree bound works in the transfer formulation. -/
theorem realizes_at_threshold {g : ℕ} (hg : 0 < g) (hd : Module.finrank ℚ K = 2*g) :
    Realizes (2^(g-1)) (field K) := by
  rw [field_eq]
  exact realizes_all_cm hg hd

#print axioms comparison_formula
#print axioms realized
#print axioms maximal
#print axioms joint_exponent_two
#print axioms real_abelian_infinite
#print axioms not_geometric_real_abelian
#print axioms realizes_at_threshold
end TorsionFields.Geometry.Wei
