import Research.Geometry.UnitTorus

/-! Comparison of the idèlic and field-theoretic bounds. In the absence of
CM, the comparison field uses the full cyclotomic tower, whereas the norm
row by itself gives only the real cyclotomic tower. -/
noncomputable section
namespace TorsionFields.Geometry
open IntermediateField NumberField
open scoped Classical

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {L : IntermediateField K ℂ}

/-- The full cyclotomic field together with all type fields, over the given base. -/
def comparisonField (K : Type) [Field K] [NumberField K] [Algebra K ℂ] : IntermediateField K ℂ :=
  rowFields (allRows K) ⊔ fullCyclotomic K

theorem comparisonField_le_unitFixed : comparisonField K ≤ unitFixed K :=
  sup_le rowFields_le_unitFixed fullCyclotomic_le_unitFixed

theorem comparisonField_le_KAb : comparisonField K ≤ KAb K :=
  comparisonField_le_unitFixed.trans unitFixed_le_KAb

lemma rowFields_le_comparisonField : rowFields (allRows K) ≤ comparisonField K := le_sup_left

theorem comparisonField_no_cm (h : ¬ ∃ E : IntermediateField ℚ K, IsCMField E) :
    comparisonField K = fullCyclotomic K := by
  apply sup_eq_right.mpr
  rw [rowFields_le]
  intro B hB
  obtain rfl : B = Set.univ := (show B = Set.univ ∨ HalfRow B from hB).resolve_right fun hb =>
    h ((exists_halfRow_iff_exists_cmSubfield K).mp ⟨B,hb⟩)
  rw [norm_field]
  exact realCyclotomic_le_full K

theorem comparisonField_has_cm (h : ∃ E : IntermediateField ℚ K, IsCMField E) :
    comparisonField K = rowFields (allRows K) := by
  obtain ⟨B,hB⟩ := (exists_halfRow_iff_exists_cmSubfield K).mpr h
  exact sup_eq_left.mpr (hB.cyclotomic_le_rowField.trans (rowField_le_rowFields (Or.inr hB)))

omit [NumberField K] in
private lemma enlarge_base {A B C : IntermediateField K ℂ} (ha : A ≤ KAb K) (hb : B ≤ KAb K)
    (hc : C ≤ KAb K) (h : FiniteOver A B) (hbc : B ≤ C) : FiniteOver A C :=
  h.trans (FiniteOver.of_le hbc) ha hb hc

theorem unitFixed_finiteOver_comparisonField : FiniteOver (unitFixed K) (comparisonField K) :=
  enlarge_base unitFixed_le_KAb (rowFields_le_KAb _) comparisonField_le_KAb
    unitFixed_finiteOver_allRows rowFields_le_comparisonField

theorem finiteOver_comparison_iff (hL : L ≤ KAb K) :
    FiniteOver L (comparisonField K) ↔ FiniteOver L (rowFields (allRows K)) := by
  exact ⟨fun h => h.trans (unitFixed_finiteOver_allRows.mono comparisonField_le_unitFixed)
    hL comparisonField_le_KAb (rowFields_le_KAb _),fun h =>
      enlarge_base hL (rowFields_le_KAb _) comparisonField_le_KAb h rowFields_le_comparisonField⟩

theorem finiteOver_unitFixed_iff (hL : L ≤ KAb K) :
    FiniteOver L (unitFixed K) ↔ FiniteOver L (comparisonField K) :=
  ⟨fun h => h.trans unitFixed_finiteOver_comparisonField hL unitFixed_le_KAb comparisonField_le_KAb,
    fun h => enlarge_base hL comparisonField_le_KAb unitFixed_le_KAb h comparisonField_le_unitFixed⟩

theorem finite_unitTorus_iff (hL : L ≤ KAb K) :
    Finite ((unitTorus K).map (recKOn hL)) ↔ FiniteOver L (unitFixed K) := by
  rw [finiteOver_unitFixed_iff hL,finiteOver_comparison_iff hL,
    finiteOver_allRows_iff_finite_unitTorus hL]

/-- One finite dimension bound suffices for all finite enlargements. -/
theorem classified_of_comparisonField (hL : L ≤ KAb K) (hle : comparisonField K ≤ L)
    (hf : FiniteOver L (comparisonField K)) : Classified (Nat.card (Row K)) L := by
  apply (classified_iff_bounds hL).mpr
  refine ⟨allRows K,⟨Set.univ,Or.inl rfl⟩,?_,rowFields_le_comparisonField.trans hle,
    (finiteOver_comparison_iff hL).mp hf⟩
  intro B hB
  rcases hB with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h,(Set.ncard_le_card _).trans (by omega)⟩

#print axioms comparisonField_no_cm
#print axioms comparisonField_has_cm
#print axioms unitFixed_finiteOver_comparisonField
#print axioms finite_unitTorus_iff
#print axioms classified_of_comparisonField
end TorsionFields.Geometry
