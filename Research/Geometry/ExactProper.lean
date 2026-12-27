import Research.Geometry.ProperNecessity
import Research.Geometry.CMRealization
import Research.Geometry.Dimension

/-! The exact proper-field theorem and its geometric dimension consequences.
The two directions have no input beyond the number field and its embedding.
In particular the lower bounds quantify over all proper Frobenius systems,
not just the abelian varieties used to construct the examples. -/
noncomputable section
namespace TorsionFields.Geometry
open AlgebraicGeometry IntermediateField NumberField TorsionFields.Rigidity.CM
open scoped Classical Pointwise

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {L : IntermediateField K ℂ}
  {d g : ℕ}

theorem Realizes.classified (h : Realizes d L) : Classified d L := by
  obtain ⟨Y,_,hpos,hdim,rfl⟩ := h
  exact Y.classified (lt_of_lt_of_le zero_lt_one hpos) hdim

/-- The arithmetic description uses a finite abelian factor and a nonempty
family of permitted rows, each with its full diagonal subgroup. -/
theorem realizes_iff_classified (hd : 0 < d) : Realizes d L ↔ Classified d L :=
  ⟨Realizes.classified,fun h => h.realizes hd⟩

/-- Main theorem, in the notation fixed in `Statement`. -/
theorem exact_proper_fields (K : Type) [Field K] [NumberField K] [Algebra K ℂ] :
    ExactProperFields K :=
  ⟨fun Y _ => Y.periodicField_eq_finiteField,zero_dimensional,norm_field K,
    fun _ hd _ => realizes_iff_classified hd⟩

/-- No positive-dimensional proper example can omit the real cyclotomic tower. -/
theorem Realizes.realCyclotomic_le (h : Realizes d L) : realCyclotomic K ≤ L :=
  h.classified.realCyclotomic_le

theorem realizes_no_cm (hK : ¬ ∃ E : IntermediateField ℚ K, IsCMField E) (hd : 0 < d) :
    Realizes d L ↔ ∃ H : IntermediateField K ℂ, FiniteDimensional K H ∧
      IsAbelianGalois K H ∧ L = H ⊔ realCyclotomic K :=
  (realizes_iff_classified hd).trans (classified_no_cm hK)

/-- At each dimension the maximal row product is itself realized. Every
other periodic field in that dimension is finite over it after compositum. -/
theorem realizes_rowsAt (K : Type) [Field K] [NumberField K] [Algebra K ℂ] (hd : 0 < d) :
    Realizes d (rowFields (rowsAt K d)) ∧ ∀ L : IntermediateField K ℂ,
      Realizes d L → FiniteOver L (rowFields (rowsAt K d)) :=
  ⟨(classified_rowsAt K d).realizes hd,fun _ h => h.classified.finiteOver_rowsAt⟩

/-- The lattice equality is over `ℤ`, without saturation. -/
theorem realizes_contains_iff (hd : 0 < d) :
    (∃ L : IntermediateField K ℂ, Realizes d L ∧ rowFields (allRows K) ≤ L) ↔
      rowLattice (rowsAt K d) = rowLattice (allRows K) := by
  simp only [realizes_iff_classified hd,classified_contains_iff]

theorem realizes_all_iff (hd : 0 < d) : Realizes d (rowFields (allRows K)) ↔
    rowLattice (rowsAt K d) = rowLattice (allRows K) :=
  (realizes_iff_classified hd).trans classified_all_iff

/-- Containment costs precisely as much dimension as exact equality. -/
theorem realizes_all_iff_contains (hd : 0 < d) : Realizes d (rowFields (allRows K)) ↔
    ∃ L : IntermediateField K ℂ, Realizes d L ∧ rowFields (allRows K) ≤ L :=
  (realizes_all_iff hd).trans (realizes_contains_iff hd).symm

/-- Includes `d = 0`: no system in the positive-dimensional class can
have an infinite noncyclotomic direction at zero cost. -/
theorem realizes_infinite_iff :
    (∃ L : IntermediateField K ℂ, Realizes d L ∧ ¬ FiniteOver L (fullCyclotomic K)) ↔
      ∃ B : Row K, HalfRow B ∧ (MulAction.orbit Aut B).ncard ≤ 2*d := by
  refine ⟨fun ⟨L,h,e⟩ => classified_infinite_iff.mp ⟨L,h.classified,e⟩,fun h => ?_⟩
  obtain ⟨L,hL,hne⟩ := classified_infinite_iff.mpr h
  obtain ⟨B,_,hb⟩ := h
  have hpos : 0 < (MulAction.orbit Aut B).ncard := by
    rw [← CMReflex.finrank_field]
    exact Module.finrank_pos
  exact ⟨L,hL.realizes (by omega),hne⟩

/-- Every CM field of degree `2g` admits an exact model at the common bound. -/
theorem realizes_all_cm [IsCMField K] (hg : 0 < g) (hd : Module.finrank ℚ K = 2*g) :
    Realizes (2^(g-1)) (rowFields (allRows K)) :=
  (classified_all_cm hg hd).realizes (by positivity)

/-- For every positive half-degree there is an actual CM field where the
bound is necessary even to go infinitely far beyond the cyclotomic field. -/
theorem geometric_exponential_threshold (hg : 0 < g) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : IsCMField F),
      Module.finrank ℚ F = 2*g ∧ ∀ (_ : Algebra F ℂ),
        Realizes (2^(g-1)) (rowFields (allRows F)) ∧ ∀ d : ℕ,
        ((∃ L : IntermediateField F ℂ, Realizes d L ∧ ¬ FiniteOver L (fullCyclotomic F)) ↔
          2^(g-1) ≤ d) := by
  obtain ⟨F,_,_,_,hd,h⟩ := exponential_threshold hg
  refine ⟨F,inferInstance,inferInstance,inferInstance,hd,fun i => ⟨realizes_all_cm hg hd,fun d => ?_⟩⟩
  exact realizes_infinite_iff.trans (classified_infinite_iff.symm.trans ((h i).2 d))

#print axioms exact_proper_fields
#print axioms realizes_contains_iff
#print axioms realizes_all_iff
#print axioms realizes_infinite_iff
#print axioms realizes_all_cm
#print axioms geometric_exponential_threshold
end TorsionFields.Geometry
