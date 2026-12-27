import Research.Geometry.FieldBounds
import Research.Geometry.IntegralKernel

/-! The integral test for inclusion of products of row fields. No degree or
nonemptiness hypotheses on the families are needed. -/
noncomputable section
namespace TorsionFields.Geometry
open IntermediateField TorsionFields.Rigidity.CM
open scoped Classical Pointwise

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {S T : Set (Row K)}

omit [NumberField K] in
private lemma fixes_inv_mul {H : IntermediateField K ℂ} (hle : H ≤ KAb K)
    {σ τ : Gal(KAb K/K)} (he : σ.toAlgHom.comp (inclusion hle) = τ.toAlgHom.comp (inclusion hle)) :
    Fixes (σ⁻¹ * τ) H := by
  intro x hx
  change σ.symm (τ x) = x
  rw [AlgEquiv.symm_apply_eq]
  exact (DFunLike.congr_fun he (⟨x.val,hx⟩ : H)).symm

/-- Even equality of the two Artin actions on an arbitrary finite abelian
layer leaves enough idèles to detect a missing integral character. -/
theorem exists_separating_idele {n : Emb K → ℤ} (hn : n ∉ rowLattice T)
    (H : IntermediateField K ℂ) [FiniteDimensional K H] [IsAbelianGalois K H] :
    ∃ t : IdeleGroup K, Fixes (recK K t) H ∧ (∀ B ∈ T, t ∈ diagonal (indicator B)) ∧
      t ∉ diagonal n := by
  let i := inclusion (abelian_le_KAb H)
  obtain ⟨u,v,he,ht,hne⟩ := separate_integral_character hn
    (fun t => (recK K t).toAlgHom.comp i)
  refine ⟨u⁻¹ * v,?_,ht,hne⟩
  rw [map_mul,map_inv]
  exact fixes_inv_mul (abelian_le_KAb H) he

theorem rowFields_le_of_lattice_le (hT : ∀ B ∈ T, B = Set.univ ∨ HalfRow B)
    (h : rowLattice S ≤ rowLattice T) : rowFields S ≤ rowFields T := by
  rw [rowFields_eq_lift_fixedField hT]
  refine iSup_le fun B => iSup_le fun hB => ?_
  exact IntermediateField.map_mono (KAb K).val (fixedField_le <| Subgroup.map_mono <|
    iInf_diagonal_le_of_mem_rowLattice (h (indicator_mem_rowLattice hB)))

theorem lattice_le_of_finiteOver (hS : ∀ B ∈ S, B = Set.univ ∨ HalfRow B)
    (hT : ∀ B ∈ T, B = Set.univ ∨ HalfRow B)
    (h : FiniteOver (rowFields S) (rowFields T)) : rowLattice S ≤ rowLattice T := by
  obtain ⟨H,_,_,he⟩ := h.factor (rowFields_le_KAb _) (rowFields_le_KAb _)
  apply Submodule.span_le.mpr
  rintro _ ⟨B,hB,g,rfl⟩
  by_contra hn
  obtain ⟨t,hH,hT',ht⟩ := exists_separating_idele hn H
  have hf : Fixes (recK K t) (H ⊔ rowFields T) :=
    Fixes.sup (abelian_le_KAb _) (rowFields_le_KAb _) hH ((recK_fixes_rowFields_iff hT t).mpr hT')
  rw [← he] at hf
  apply ht
  rw [diagonal_indicator_smul]
  exact (recK_fixes_rowFields_iff hS t).mp (hf.mono le_sup_left) B hB

/-- Finite relative degree is equivalent to containment, and both are equivalent
    to *integral*, not merely rational, inclusion of the row lattices. -/
theorem integral_test (hS : ∀ B ∈ S, B = Set.univ ∨ HalfRow B)
    (hT : ∀ B ∈ T, B = Set.univ ∨ HalfRow B) :
    (FiniteOver (rowFields S) (rowFields T) ↔ rowFields S ≤ rowFields T) ∧
    (rowFields S ≤ rowFields T ↔ rowLattice S ≤ rowLattice T) := by
  have ha := lattice_le_of_finiteOver hS hT
  have hb := rowFields_le_of_lattice_le (S := S) hT
  exact ⟨⟨fun h => hb (ha h),FiniteOver.of_le⟩,⟨fun h => ha (FiniteOver.of_le h),hb⟩⟩

theorem rowFields_eq_iff (hS : ∀ B ∈ S, B = Set.univ ∨ HalfRow B)
    (hT : ∀ B ∈ T, B = Set.univ ∨ HalfRow B) :
    rowFields S = rowFields T ↔ rowLattice S = rowLattice T := by
  rw [le_antisymm_iff, (integral_test hS hT).2, (integral_test hT hS).2, le_antisymm_iff]

/-- Finite abelian extensions cannot turn distinct base products into one field. -/
theorem no_finite_error (hS : ∀ B ∈ S, B = Set.univ ∨ HalfRow B)
    (hT : ∀ B ∈ T, B = Set.univ ∨ HalfRow B)
    (H J : IntermediateField K ℂ) [FiniteDimensional K H] [FiniteDimensional K J]
    (he : H ⊔ rowFields S = J ⊔ rowFields T) : rowFields S = rowFields T :=
  le_antisymm ((integral_test hS hT).1.mp (FiniteOver.of_le_sup J (he ▸ le_sup_right)))
    ((integral_test hT hS).1.mp (FiniteOver.of_le_sup H (he.symm ▸ le_sup_right)))

#print axioms exists_separating_idele
#print axioms integral_test
#print axioms no_finite_error
end TorsionFields.Geometry
