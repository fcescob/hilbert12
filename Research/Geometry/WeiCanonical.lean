import Research.Geometry.WeiAdjacent
import Research.Geometry.WeiConjugate
import Research.Geometry.WeiExtensionNorm
import Research.Geometry.WeiTransferDescent
import Research.Geometry.ComparisonArithmetic

/-! Two adjacent CM rows give the full transfer field. The finite scalar
is shared across places, and the correction at infinity is made over the
real subfield before extending to the CM field. -/
noncomputable section
namespace TorsionFields.Geometry.Wei
open NumberField IntermediateField TorsionFields.Rigidity.CM
open GlobalClassFieldTheory.Reciprocity
open scoped Classical

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] [IsCMField K]
  {B C : Row K} {i : Emb K} {t : IdeleGroup K}

lemma transfer_mem_diagonal (hB : HalfRow B) (ht : recK K t ∈ subgroup K) :
    t ∈ diagonal (indicator B) := by
  obtain ⟨s,hs,he⟩ := ht
  have hf := (recKOn_eq_one_iff _ _).mp hs
  have hn := (finitePrincipal_iff_exists_fixes s).mpr ⟨s,rfl,hf⟩
  have hd := (extension_mem_diagonal_iff hB s).mpr hn
  change recK K (IdeleGroup.extension (Plus K) K s) = recK K t at he
  rw [← recK_fixes_rowField_iff (Or.inr hB),← he]
  exact (recK_fixes_rowField_iff (Or.inr hB) _).mpr hd

/-- The diagonal quotient of the two characters is the character of
`t/bar(t)` at `i`. Descent of this ratio removes the global factor. -/
theorem transfer_of_adjacent (hB : HalfRow B)
    (h : indicator B - indicator C = Pi.single i 1 - Pi.single (cc • i) 1)
    (hb : t ∈ diagonal (indicator B)) (hc : t ∈ diagonal (indicator C)) :
    recK K t ∈ subgroup K := by
  obtain ⟨_,hdiv⟩ := exists_principal_div_bar_of_adjacent h hb hc
  obtain ⟨a,s,hs⟩ := exists_principal_mul_extension_of_div_bar hdiv
  have he : recK K t = transfer K s := by
    have hp : recK K (IdeleGroup.principalIdele K a) = 1 :=
      inv_eq_one.mpr (infiniteGlobalArtinMonoidHom_principalIdele _)
    rw [recK_eq_of_finite_eq hs,map_mul,hp,one_mul]
    rfl
  have hd : IdeleGroup.extension (Plus K) K s ∈ diagonal (indicator B) := by
    let H := diagonal (indicator B)
    have ha : IdeleGroup.principalIdele K a ∈ H := principalSubgroup_le_diagonal _ ⟨a,rfl⟩
    have hq : t / (IdeleGroup.principalIdele K a * IdeleGroup.extension (Plus K) K s) ∈ H :=
      mem_diagonal_of_finite_one _ _ (by rw [Prod.snd_div,hs,div_self'])
    have hprod := H.div_mem hb hq
    rw [div_div_cancel] at hprod
    exact (H.mul_mem_cancel_left ha).mp hprod
  obtain ⟨z,hz,hf⟩ := (finitePrincipal_iff_exists_fixes s).mp ((extension_mem_diagonal_iff hB s).mp hd)
  exact ⟨z,(recKOn_eq_one_iff _ _).mpr hf,((transfer_eq_of_finite_eq K hz).symm.trans he.symm)⟩

/-- The reciprocity image is exactly the transfer subgroup, not merely a
dense subgroup of it, and not only its identity component. -/
theorem mem_subgroup_iff (t : IdeleGroup K) :
    recK K t ∈ subgroup K ↔ t ∈ jointDiagonal (allRows K) := by
  obtain ⟨B,C,hB,hC,h⟩ := exists_adjacent (IsAlgClosed.lift : Emb K)
  rw [mem_jointDiagonal]
  refine ⟨fun ht T hT => ?_,fun ht => transfer_of_adjacent hB h (ht B (Or.inr hB)) (ht C (Or.inr hC))⟩
  rcases hT with rfl | hT
  · exact hB.diagonal_le_univ (transfer_mem_diagonal hB ht)
  · exact transfer_mem_diagonal hT ht

theorem subgroup_eq (K : Type) [Field K] [NumberField K] [Algebra K ℂ] [IsCMField K] :
    subgroup K = (jointDiagonal (allRows K)).map (recK K) := by
  apply le_antisymm
  · intro σ hσ
    obtain ⟨t,rfl⟩ := recK_surjective σ
    exact ⟨t,(mem_subgroup_iff t).mp hσ,rfl⟩
  · rintro _ ⟨t,ht,rfl⟩
    exact (mem_subgroup_iff t).mpr ht

/-- Wei's field, defined by transfer from the full cyclotomic kernel of `K⁺`. -/
theorem field_eq (K : Type) [Field K] [NumberField K] [Algebra K ℂ] [IsCMField K] :
    field K = rowFields (allRows K) := by
  rw [field,subgroup_eq,rowFields_eq_lift_fixedField (S := allRows K) (fun _ h => h)]
  rfl

theorem fixes_field_iff (t : IdeleGroup K) :
    Fixes (recK K t) (field K) ↔ recK K t ∈ subgroup K := by
  rw [field_eq,mem_subgroup_iff,mem_jointDiagonal_iff_fixes (S := allRows K) (fun _ h => h)]

theorem field_eq_adjacent (hB : HalfRow B) (hC : HalfRow C)
    (h : indicator B - indicator C = Pi.single i 1 - Pi.single (cc • i) 1) :
    field K = rowField B ⊔ rowField C := by
  have ha : rowField B ⊔ rowField C ≤ KAb K := sup_le (rowField_le_KAb _) (rowField_le_KAb _)
  apply le_antisymm
  · apply (le_iff_recK_fixes (lift_le _) ha).mpr
    intro t ht
    apply (fixes_field_iff _).mpr
    exact transfer_of_adjacent hB h
      ((recK_fixes_rowField_iff (Or.inr hB) t).mp (ht.mono le_sup_left))
      ((recK_fixes_rowField_iff (Or.inr hC) t).mp (ht.mono le_sup_right))
  · rw [field_eq]
    exact sup_le (rowField_le_rowFields (Or.inr hB)) (rowField_le_rowFields (Or.inr hC))

theorem comparisonField_eq (K : Type) [Field K] [NumberField K] [Algebra K ℂ] [IsCMField K] :
    comparisonField K = field K := by
  obtain ⟨B,_,hB,_⟩ := exists_adjacent (IsAlgClosed.lift : Emb K)
  rw [field_eq]
  exact comparisonField_has_cm ((exists_halfRow_iff_exists_cmSubfield K).mp ⟨B,hB⟩)

#print axioms transfer_of_adjacent
#print axioms field_eq
#print axioms field_eq_adjacent
#print axioms fixes_field_iff
#print axioms comparisonField_eq
end TorsionFields.Geometry.Wei
