import Research.Geometry.Realization
import Research.Geometry.CMExhaustion
import Research.Geometry.LatticeCriterion
import Research.Geometry.OrbitFamilies
import Mathlib.Analysis.Complex.IsIntegral

/-! Dimension constraints on the arithmetic side of the classification.
Comparison is over the actual cyclotomic compositum, including when the base
field has a CM subfield but is not itself CM. -/
noncomputable section
namespace TorsionFields.Geometry
open IntermediateField NumberField TorsionFields.Rigidity.CM
open scoped Classical Pointwise

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {B : Row K} {d g : ℕ}
  {L : IntermediateField K ℂ} {S T : Set (Row K)}

abbrev fullCyclotomic (K : Type) [Field K] [Algebra K ℂ] : IntermediateField K ℂ :=
  adjoin K {z : ℂ | IsOfFinOrder z}

lemma fullCyclotomic_le_KAb (K : Type) [Field K] [Algebra K ℂ] : fullCyclotomic K ≤ KAb K :=
  adjoin_le_iff.mpr fun _ hz => torsion_mem_KAb hz

lemma realCyclotomic_le_full (K : Type) [Field K] [NumberField K] [Algebra K ℂ] :
    realCyclotomic K ≤ fullCyclotomic K := by
  apply adjoin_le_iff.mpr
  rintro _ ⟨z,hz,rfl⟩
  have h : z ∈ fullCyclotomic K := subset_adjoin _ _ hz
  exact add_mem h (inv_mem h)

/-- The traces of `z` and `I*z` recover `z` once `I` is adjoined. -/
theorem fullCyclotomic_eq (K : Type) [Field K] [NumberField K] [Algebra K ℂ] :
    fullCyclotomic K = K⟮Complex.I⟯ ⊔ realCyclotomic K := by
  have hi : IsOfFinOrder Complex.I := isOfFinOrder_iff_pow_eq_one.mpr
    ⟨4,by decide,Complex.I_pow_four⟩
  refine le_antisymm (adjoin_le_iff.mpr ?_) (sup_le (adjoin_le_iff.mpr
    (Set.singleton_subset_iff.mpr (subset_adjoin K _ hi))) (realCyclotomic_le_full K))
  intro z hz
  let E := K⟮Complex.I⟯ ⊔ realCyclotomic K
  have hI : Complex.I ∈ E := (le_sup_left : K⟮Complex.I⟯ ≤ E) (mem_adjoin_simple_self K _)
  have h (w : ℂ) (hw : IsOfFinOrder w) : w + w⁻¹ ∈ E :=
    (le_sup_right : realCyclotomic K ≤ E) (subset_adjoin _ _ ⟨w,hw,rfl⟩)
  have he : z = ((z + z⁻¹) - Complex.I * (Complex.I * z + (Complex.I * z)⁻¹)) / 2 := by
    rw [mul_inv,Complex.inv_I,mul_add,← mul_assoc,Complex.I_mul_I,← mul_assoc,
      mul_neg,Complex.I_mul_I]
    ring
  exact he.symm ▸ (E.div_mem (E.sub_mem (h z hz) (E.mul_mem hI (h _ (hi.mul hz))))
    (by simp : (2 : ℂ) ∈ E))

lemma fullCyclotomic_finiteOver (K : Type) [Field K] [NumberField K] [Algebra K ℂ] :
    FiniteOver (fullCyclotomic K) (realCyclotomic K) := by
  have : FiniteDimensional K K⟮Complex.I⟯ := adjoin.finiteDimensional (Complex.isIntegral_I K)
  exact FiniteOver.of_le_sup K⟮Complex.I⟯ (fullCyclotomic_eq K).le

/-- No half-row field becomes finite after adjoining all roots of unity. -/
theorem HalfRow.not_finiteOver_cyclotomic (hB : HalfRow B) :
    ¬ FiniteOver (rowField B) (fullCyclotomic K) := by
  intro h
  have ha := (realCyclotomic_le_full K).trans (fullCyclotomic_le_KAb K)
  have h' := h.trans (fullCyclotomic_finiteOver K) (rowField_le_KAb B) (fullCyclotomic_le_KAb K) ha
  have hf : FiniteOver (rowFields {B}) (rowFields {(Set.univ : Row K)}) := by
    rwa [rowFields_singleton,rowFields_singleton,norm_field]
  have hl := lattice_le_of_finiteOver (fun _ hx => Or.inr (Set.mem_singleton_iff.mp hx ▸ hB))
    (fun _ hx => Or.inl (Set.mem_singleton_iff.mp hx)) hf
  exact hB.notMem_norm_lattice (hl (indicator_mem_rowLattice (Set.mem_singleton B)))

omit [Algebra K ℂ] in
lemma Allowed.row (h : Allowed d B) : B = Set.univ ∨ HalfRow B := h.imp_right And.left

omit [Algebra K ℂ] in
lemma rowLattice_mono (h : S ⊆ T) : rowLattice S ≤ rowLattice T := by
  apply Submodule.span_le.mpr
  rintro _ ⟨C,hC,x,rfl⟩
  exact indicator_smul_mem_rowLattice (h hC) x

lemma rowFields_mono (h : S ⊆ T) : rowFields S ≤ rowFields T :=
  rowFields_le.mpr fun _ hx => rowField_le_rowFields (h hx)

lemma classified_rowFields (hs : S.Nonempty) (ha : ∀ B ∈ S, Allowed d B) :
    Classified d (rowFields S) := by
  have h : IsAbelianGalois K (⊥ : IntermediateField K ℂ) :=
    IsAbelianGalois.of_algHom (inclusion (bot_le : (⊥ : IntermediateField K ℂ) ≤ KAb K))
  exact ⟨⊥,inferInstance,h,S,hs,ha,(bot_sup_eq _).symm⟩

/-- The largest base family available at the given cost. -/
def rowsAt (K : Type) [Field K] [NumberField K] (d : ℕ) : Set (Row K) := {B | Allowed d B}

def allRows (K : Type) [Field K] [NumberField K] : Set (Row K) := {B | B = Set.univ ∨ HalfRow B}

lemma classified_rowsAt (K : Type) [Field K] [NumberField K] [Algebra K ℂ] (d : ℕ) :
    Classified d (rowFields (rowsAt K d)) :=
  classified_rowFields ⟨Set.univ,Or.inl rfl⟩ fun _ h => h

lemma Classified.finiteOver_rowsAt (h : Classified d L) : FiniteOver L (rowFields (rowsAt K d)) := by
  obtain ⟨H,_,_,U,_,ha,rfl⟩ := h
  exact FiniteOver.of_le_sup H (sup_le_sup_left (rowFields_mono (fun _ h => ha _ h)) _)

/-- Containment and exact equality have the same least dimension. This is the
integer lattice formula, without a minimization over intermediate fields. -/
theorem classified_contains_iff :
    (∃ L : IntermediateField K ℂ, Classified d L ∧ rowFields (allRows K) ≤ L) ↔
      rowLattice (rowsAt K d) = rowLattice (allRows K) := by
  have hsub : rowsAt K d ⊆ allRows K := fun _ h => Allowed.row h
  constructor
  · rintro ⟨L,hl,h⟩
    exact le_antisymm (rowLattice_mono hsub) (lattice_le_of_finiteOver (fun _ h => h)
      (fun _ h => Allowed.row h) (hl.finiteOver_rowsAt.mono h))
  · intro h
    exact ⟨_,classified_rowsAt K d,rowFields_le_of_lattice_le (fun _ h => Allowed.row h) h.ge⟩

theorem classified_all_iff :
    Classified d (rowFields (allRows K)) ↔ rowLattice (rowsAt K d) = rowLattice (allRows K) := by
  refine ⟨fun h => classified_contains_iff.mp ⟨_,h,le_rfl⟩,fun h => ?_⟩
  have he : rowFields (rowsAt K d) = rowFields (allRows K) :=
    (rowFields_eq_iff (fun _ hx => Allowed.row hx) (fun _ hx => hx)).mpr h
  rw [← he]
  exact classified_rowsAt _ _

/-- There is a non-cyclotomic direction precisely when some type fits. -/
theorem classified_infinite_iff :
    (∃ L : IntermediateField K ℂ, Classified d L ∧ ¬ FiniteOver L (fullCyclotomic K)) ↔
      ∃ B : Row K, HalfRow B ∧ (MulAction.orbit Aut B).ncard ≤ 2*d := by
  constructor
  · rintro ⟨_,⟨H,_,_,U,_,ha,rfl⟩,hne⟩
    by_contra hn
    apply hne
    refine FiniteOver.of_le_sup H (sup_le_sup_left (rowFields_le.mpr ?_) _)
    intro C hc
    have he := (ha C hc).resolve_right (fun h => hn ⟨C,h⟩)
    rw [he,norm_field]
    exact realCyclotomic_le_full K
  · rintro ⟨B,hB,hc⟩
    have h : Classified d (rowFields {B}) := classified_rowFields (Set.singleton_nonempty _)
      (by rintro _ rfl; exact Or.inr ⟨hB,hc⟩)
    rw [rowFields_singleton] at h
    exact ⟨_,h,hB.not_finiteOver_cyclotomic⟩

omit [Algebra K ℂ] in
lemma rowsAt_eq_all [IsCMField K] (hg : 0 < g) (hd : Module.finrank ℚ K = 2*g) :
    rowsAt K (2^(g-1)) = allRows K := by
  refine Set.Subset.antisymm (fun _ h => Allowed.row h) ?_
  rintro B (h | h)
  · exact Or.inl h
  · exact Or.inr ⟨h,(h.orbit_le hd).trans_eq (by
      rw [mul_comm 2,← pow_succ,Nat.sub_add_cancel hg])⟩

theorem classified_all_cm [IsCMField K] (hg : 0 < g) (hd : Module.finrank ℚ K = 2*g) :
    Classified (2^(g-1)) (rowFields (allRows K)) :=
  classified_all_iff.mpr (congrArg rowLattice (rowsAt_eq_all hg hd))

/-- The sharp threshold is attained by genuine CM fields in every even degree,
for every choice of complex embedding of the base. -/
theorem exponential_threshold (hg : 0 < g) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : IsCMField F),
      Module.finrank ℚ F = 2*g ∧ ∀ (_ : Algebra F ℂ),
        Classified (2^(g-1)) (rowFields (allRows F)) ∧ ∀ d : ℕ,
        ((∃ L : IntermediateField F ℂ, Classified d L ∧ ¬ FiniteOver L (fullCyclotomic F)) ↔
          2^(g-1) ≤ d) := by
  obtain ⟨F,_,_,_,hd,ho⟩ := exists_exponential_cm hg
  refine ⟨F,inferInstance,inferInstance,inferInstance,hd,fun _ => ⟨classified_all_cm hg hd,?_⟩⟩
  intro d
  rw [classified_infinite_iff]
  have he : 2^g = 2*2^(g-1) := by rw [mul_comm,← pow_succ,Nat.sub_add_cancel hg]
  constructor
  · rintro ⟨B,hB,hc⟩
    rw [ho B hB,he] at hc
    omega
  · intro h
    obtain ⟨B,hB⟩ := exists_halfRow F
    exact ⟨B,hB,by rw [ho B hB,he]; omega⟩

#print axioms fullCyclotomic_eq
#print axioms HalfRow.not_finiteOver_cyclotomic
#print axioms classified_all_iff
#print axioms classified_contains_iff
#print axioms classified_infinite_iff
#print axioms exponential_threshold
end TorsionFields.Geometry
