import Research.Geometry.WeiNormTower
import Research.Geometry.CMExhaustionNorm
import Research.Geometry.ComparisonArithmetic
import Research.Geometry.WeiRational

/-! Pullback of a type field is compositum, with the original field of
definition inside the same complex overfield. -/
noncomputable section
namespace TorsionFields.Geometry.Wei
open NumberField IntermediateField TorsionFields.Rigidity.CM
open scoped Classical

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]

theorem rowField_adjoin (E : IntermediateField ℚ K) [IsCMField E] {B : Row E} (hB : HalfRow B) :
    rowField (restrictEmb E ⁻¹' B) = adjoin K (rowField B : Set ℂ) := by
  have h (t : IdeleGroup K) : Fixes (recK K t) (rowField (restrictEmb E ⁻¹' B)) ↔
      Fixes (recK K t) (adjoin K (rowField B : Set ℂ)) := by
    rw [fixes_adjoin_iff (rowField_le_KAb B),Fixes,Fixes,
      recK_fixes_rowField_iff (Or.inr (halfRow_of_cmType E hB.isHalf)),
      recK_fixes_rowField_iff (Or.inr hB),diagonal_restrictEmb]
    rfl
  exact le_antisymm ((le_iff_recK_fixes (rowField_le_KAb _) (adjoin_le_KAb K (rowField_le_KAb B))).mpr
    fun t => (h t).mpr) ((le_iff_recK_fixes (adjoin_le_KAb K (rowField_le_KAb B))
      (rowField_le_KAb _)).mpr fun t => (h t).mp)

/-- The arithmetic comparison field when no CM type occurs. -/
theorem comparison_no_cm (h : ¬∃ E : IntermediateField ℚ K, IsCMField E) :
    comparisonField K = adjoin K (KAb ℚ : Set ℂ) :=
  (comparisonField_no_cm h).trans (fullCyclotomic_eq_adjoin_KAb_rat K)

omit [Algebra K ℂ] in
private lemma pullback_iff [IsCMField (evenField K)] (t : IdeleGroup K) :
    t ∈ jointDiagonal (allRows K) ↔
      IdeleGroup.norm (evenField K) K t ∈ jointDiagonal (allRows (evenField K)) := by
  rw [mem_jointDiagonal,mem_jointDiagonal]
  constructor
  · intro h B hB
    rw [← Subgroup.mem_comap,← diagonal_restrictEmb]
    apply h
    rcases hB with rfl | hB
    · exact Or.inl Set.preimage_univ
    · exact Or.inr (halfRow_of_cmType _ hB.isHalf)
  · intro h B hB
    obtain ⟨Φ,hΦ,he⟩ : ∃ Φ ∈ allRows (evenField K), B = restrictEmb (evenField K) ⁻¹' Φ := by
      rcases hB with rfl | hB
      · exact ⟨Set.univ,Or.inl rfl,Set.preimage_univ.symm⟩
      obtain ⟨Φ,hΦ,h⟩ := hB.descends
      exact ⟨Φ,Or.inr ((halfRow_iff_isHalf _).mpr hΦ),h⟩
    rw [he,diagonal_restrictEmb]
    exact h Φ hΦ

theorem allRows_adjoin [IsCMField (evenField K)] : rowFields (allRows K) =
    adjoin K (rowFields (allRows (evenField K)) : Set ℂ) := by
  have h (t : IdeleGroup K) : Fixes (recK K t) (rowFields (allRows K)) ↔
      Fixes (recK K t) (adjoin K (rowFields (allRows (evenField K)) : Set ℂ)) := by
    rw [fixes_adjoin_iff (rowFields_le_KAb _),
      ← mem_jointDiagonal_iff_fixes (S := allRows K) (fun _ h => h),
      ← mem_jointDiagonal_iff_fixes (S := allRows (evenField K)) (fun _ h => h),pullback_iff]
  exact le_antisymm ((le_iff_recK_fixes (rowFields_le_KAb _) (adjoin_le_KAb K (rowFields_le_KAb _))).mpr
    fun t => (h t).mpr) ((le_iff_recK_fixes (adjoin_le_KAb K (rowFields_le_KAb _))
      (rowFields_le_KAb _)).mpr fun t => (h t).mp)

#print axioms rowField_adjoin
#print axioms comparison_no_cm
#print axioms allRows_adjoin
end TorsionFields.Geometry.Wei
