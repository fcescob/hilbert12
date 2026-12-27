import Research.Geometry.ProperPeriod
import Research.Geometry.Coproduct
import Research.Geometry.LineModels
import Research.Geometry.CyclotomicIdeles
import Research.Geometry.HalfRows
import Research.Geometry.RowMonomials

/-! Realization is stable under finite unions of models. In particular neither
adjoining a finite abelian extension nor combining several rows costs an extra
dimension. The norm row and the full cyclotomic field have actual line models. -/
noncomputable section
namespace TorsionFields.Geometry
open AlgebraicGeometry IntermediateField NumberField
open scoped Classical Pointwise

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
variable {d : ℕ} {L M : IntermediateField K ℂ} {S : Set (Row K)}

lemma Realizes.le_KAb (h : Realizes d L) : L ≤ KAb K := by
  obtain ⟨Y, _, _, _, rfl⟩ := h
  exact Y.periodicField_le_KAb

lemma Realizes.mono {e : ℕ} (h : Realizes d L) (he : d ≤ e) : Realizes e L := by
  obtain ⟨Y,hp,hd,hu,rfl⟩ := h
  exact ⟨Y,hp,hd,hu.trans (by exact_mod_cast he),rfl⟩

lemma Realizes.sup (h : Realizes d L) (h' : Realizes d M) : Realizes d (L ⊔ M) := by
  obtain ⟨Y,hy,h₁,h₂,rfl⟩ := h
  obtain ⟨Z,hz,_,h₃,rfl⟩ := h'
  obtain ⟨W,hw,hd,_,hf⟩ := Y.exists_proper_coproduct Z
  exact ⟨W,hw,hd.symm ▸ h₁.trans (le_max_left _ Z.dim),hd.symm ▸ max_le h₂ h₃,hf⟩

lemma Realizes.adjoin_finite (h : Realizes d L) (H : IntermediateField K ℂ)
    [FiniteDimensional K H] [IsAbelianGalois K H] : Realizes d (H ⊔ L) := by
  obtain ⟨Y,hy,h₁,h₂,rfl⟩ := h
  obtain ⟨Z,hz,h₀,rfl⟩ := (zero_dimensional H).mpr ⟨inferInstance,inferInstance⟩
  obtain ⟨W,hw,hd,_,hf⟩ := Z.exists_proper_coproduct Y
  rw [h₀,max_eq_right (zero_le_one.trans h₁)] at hd
  exact ⟨W,hw,hd.symm ▸ h₁,hd.symm ▸ h₂,hf⟩

theorem realizes_realCyclotomic (K : Type) [Field K] [NumberField K] [Algebra K ℂ] :
    Realizes 1 (realCyclotomic K) := by
  obtain ⟨Y,hp,hd,hf⟩ := exists_real_model K
  exact ⟨Y,hp,hd.ge,by simpa only [Nat.cast_one] using hd.le,Y.periodicField_eq_finiteField.trans hf⟩

theorem realizes_cyclotomic (K : Type) [Field K] [NumberField K] [Algebra K ℂ] :
    Realizes 1 (adjoin K {z : ℂ | IsOfFinOrder z}) := by
  obtain ⟨Y,hp,hd,hf⟩ := exists_cyclotomic_model K
  exact ⟨Y,hp,hd.ge,by simpa only [Nat.cast_one] using hd.le,Y.periodicField_eq_finiteField.trans hf⟩

lemma rowField_le_rowFields {B : Row K} (h : B ∈ S) : rowField B ≤ rowFields S :=
  le_iSup_of_le B (le_iSup_of_le h le_rfl)

lemma rowFields_le : rowFields S ≤ L ↔ ∀ B ∈ S, rowField B ≤ L := by
  simp only [rowFields, iSup_le_iff]

@[simp] lemma rowFields_singleton (B : Row K) : rowFields {B} = rowField B := by
  simp [rowFields]

lemma rowFields_insert (B : Row K) : rowFields (insert B S) = rowField B ⊔ rowFields S := by
  apply le_antisymm
  · rw [rowFields_le]
    rintro C (rfl | h)
    · exact le_sup_left
    · exact le_sup_of_le_right (rowField_le_rowFields h)
  · exact sup_le (rowField_le_rowFields (Set.mem_insert _ _))
      (rowFields_le.mpr fun _ h => rowField_le_rowFields (.inr h))

theorem realizes_rowFields (hs : S.Nonempty) (h : ∀ B ∈ S, Realizes d (rowField B)) :
    Realizes d (rowFields S) := by
  obtain ⟨B,hB⟩ := hs
  suffices ∀ T : Set (Row K), T ⊆ S → Realizes d (rowFields (insert B T)) by
    simpa only [Set.insert_eq_of_mem hB] using this S Set.Subset.rfl
  intro T
  induction T, Set.toFinite T using Set.Finite.induction_on with
  | empty => exact fun _ => by simpa using h B hB
  | @insert C T _ _ ih =>
    intro hT
    rw [Set.insert_comm, rowFields_insert]
    exact (h C (hT <| Set.mem_insert _ _)).sup (ih fun _ hx => hT (.inr hx))

lemma Allowed.realCyclotomic_le {B : Row K} (hB : Allowed d B) :
    realCyclotomic K ≤ rowField B := by
  rw [← norm_field]
  rcases hB with (rfl | ⟨hh,_⟩)
  · exact le_rfl
  · exact hh.rowField_univ_le

lemma Classified.realCyclotomic_le (h : Classified d L) : realCyclotomic K ≤ L := by
  obtain ⟨_,_,_,_,⟨B,hB⟩,ha,rfl⟩ := h
  exact le_sup_of_le_right ((ha _ hB).realCyclotomic_le.trans (rowField_le_rowFields hB))

lemma classified_norm (d : ℕ) (H : IntermediateField K ℂ) [FiniteDimensional K H]
    [IsAbelianGalois K H] : Classified d (H ⊔ realCyclotomic K) := by
  refine ⟨H,inferInstance,inferInstance,{Set.univ},Set.singleton_nonempty _,?_,?_⟩
  · rintro _ rfl
    exact Or.inl rfl
  · rw [rowFields_singleton,norm_field]

/-- Over fields without CM subfields there are no other rows at any dimension. -/
theorem classified_no_cm (hK : ¬ ∃ E : IntermediateField ℚ K, IsCMField E) :
    Classified d L ↔ ∃ H : IntermediateField K ℂ, FiniteDimensional K H ∧
      IsAbelianGalois K H ∧ L = H ⊔ realCyclotomic K := by
  constructor
  · rintro ⟨H,hf,ha,T,⟨B,hB⟩,ht,rfl⟩
    have he (C) (hC : C ∈ T) : C = Set.univ := (ht C hC).resolve_right fun hc =>
      (no_cmSubfield_iff_no_halfRow K).mp hK ⟨C,hc.1⟩
    have ht' : T = {Set.univ} := Set.Subset.antisymm (fun C h => he C h)
      (Set.singleton_subset_iff.mpr (he B hB ▸ hB))
    exact ⟨H,hf,ha,by rw [ht',rowFields_singleton,norm_field]⟩
  · rintro ⟨H,_,_,rfl⟩
    exact classified_norm d H

theorem realizes_of_classified_no_cm (hK : ¬ ∃ E : IntermediateField ℚ K, IsCMField E)
    (h : Classified d L) : Realizes 1 L := by
  obtain ⟨H,_,_,rfl⟩ := (classified_no_cm hK).mp h
  exact (realizes_realCyclotomic K).adjoin_finite H

/-- Adjoining the finite factor and taking the coproduct, once individual
half rows have been constructed. -/
lemma Classified.realizes_of_rows (h : Classified d L) (hd : 0 < d)
    (hr : ∀ B : Row K, HalfRow B → (MulAction.orbit Aut B).ncard ≤ 2*d →
      Realizes d (rowField B)) : Realizes d L := by
  obtain ⟨H,_,_,T,hT,ha,rfl⟩ := h
  refine (realizes_rowFields hT ?_).adjoin_finite H
  intro B hB
  rcases ha B hB with (rfl | ⟨hh,hc⟩)
  · rw [norm_field]
    exact (realizes_realCyclotomic K).mono hd
  · exact hr B hh hc

#print axioms realizes_realCyclotomic
#print axioms realizes_cyclotomic
#print axioms realizes_of_classified_no_cm
#print axioms Classified.realizes_of_rows
end TorsionFields.Geometry
