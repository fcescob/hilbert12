import Research.Geometry.DiagonalKernelClosed
import Research.Geometry.DiagonalKernelRay

noncomputable section
namespace TorsionFields.Geometry
open IntermediateField TorsionFields.Rigidity.CM
open scoped Classical

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {B : Row K} {S : Set (Row K)}

/-- The diagonal test gives the exact pointwise fixing group of the row field. -/
theorem recK_fixes_rowField_iff (hB : B = Set.univ ∨ HalfRow B) (u : IdeleGroup K) :
    (∀ x : KAb K, (x : ℂ) ∈ rowField B → recK K u x = x) ↔ u ∈ diagonal (indicator B) := by
  simp only [rowField, mem_lift, ← IntermediateField.mem_fixingSubgroup_iff]
  exact recK_mem_fixingSubgroup_iff _ (principalSubgroup_le_diagonal _)
    (mem_diagonal_of_finite_one _) (isClosed_diagonal hB) u

/-- The reciprocity image itself is closed in the Krull topology. -/
theorem isClosed_diagonal_map_recK (hB : B = Set.univ ∨ HalfRow B) :
    IsClosed (((diagonal (indicator B)).map (recK K)) : Set Gal(KAb K/K)) := by
  let H := (diagonal (indicator B)).map (recK K)
  have he : (fixedField H).fixingSubgroup.comap (recK K) = diagonal (indicator B) := by
    ext u
    exact recK_mem_fixingSubgroup_iff _ (principalSubgroup_le_diagonal _)
      (mem_diagonal_of_finite_one _) (isClosed_diagonal hB) u
  rw [← he, Subgroup.map_comap_eq_self_of_surjective recK_surjective]
  exact InfiniteGalois.fixingSubgroup_isClosed _

private lemma rowFields_lift (S : Set (Row K)) : rowFields S =
    lift (F := KAb K) (⨆ B ∈ S, fixedField ((diagonal (indicator B)).map (recK K))) := by
  simp only [rowFields, rowField, lift, IntermediateField.map_iSup]

private lemma fixing_rows (hS : ∀ B ∈ S, B = Set.univ ∨ HalfRow B) (u : IdeleGroup K) :
    recK K u ∈ (⨆ B ∈ S, fixedField ((diagonal (indicator B)).map (recK K))).fixingSubgroup ↔
      ∀ B ∈ S, u ∈ diagonal (indicator B) := by
  rw [← Subgroup.zpowers_le, ← IntermediateField.le_iff_le, iSup₂_le_iff]
  simp only [IntermediateField.le_iff_le, Subgroup.zpowers_le]
  exact forall_congr' fun B => forall_congr' fun hB =>
    recK_mem_fixingSubgroup_iff _ (principalSubgroup_le_diagonal _)
      (mem_diagonal_of_finite_one _) (isClosed_diagonal (hS B hB)) u

/-- Each row has its own global scalar, common to every finite place. -/
theorem recK_fixes_rowFields_iff (hS : ∀ B ∈ S, B = Set.univ ∨ HalfRow B) (u : IdeleGroup K) :
    (∀ x : KAb K, (x : ℂ) ∈ rowFields S → recK K u x = x) ↔
      ∀ B ∈ S, u ∈ diagonal (indicator B) := by
  simp only [rowFields_lift, mem_lift, ← IntermediateField.mem_fixingSubgroup_iff]
  exact fixing_rows hS u

/-- One may intersect the idelic tests before passing to the fixed field. -/
theorem rowFields_eq_lift_fixedField (hS : ∀ B ∈ S, B = Set.univ ∨ HalfRow B) :
    rowFields S = lift (F := KAb K)
      (fixedField ((⨅ B ∈ S, diagonal (indicator B)).map (recK K))) := by
  let F := ⨆ B ∈ S, fixedField ((diagonal (indicator B)).map (recK K))
  have he : F.fixingSubgroup.comap (recK K) = ⨅ B ∈ S, diagonal (indicator B) := by
    ext u
    simp only [Subgroup.mem_comap, Subgroup.mem_iInf]
    exact fixing_rows hS u
  rw [← he, Subgroup.map_comap_eq_self_of_surjective recK_surjective,
    InfiniteGalois.fixedField_fixingSubgroup]
  exact rowFields_lift S

#print axioms recK_fixes_rowField_iff
#print axioms recK_fixes_rowFields_iff
#print axioms isClosed_diagonal_map_recK
#print axioms rowFields_eq_lift_fixedField

end TorsionFields.Geometry
