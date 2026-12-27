import Research.Geometry.IdelicIndex

noncomputable section
namespace TorsionFields.Geometry
open DiagonalKernel IntermediateField TorsionFields.Rigidity.CM
open scoped Classical TensorProduct

variable {K : Type} [Field K] [NumberField K] {S : Set (Row K)} {v : Place ℚ}
  {u t : IdeleGroup K}

/-- The full integral kernel over one rational prime, extended by one at
infinity and at every other prime. No connected-component condition is imposed. -/
def blockKernel (S : Set (Row K)) (v : Place ℚ) : Subgroup (IdeleGroup K) where
  carrier := {u | u ∈ localKernel S ∧ u.1 = 1 ∧ ∀ w : Place ℚ, w ≠ v → component K w u = 1}
  one_mem' := ⟨Subgroup.one_mem _, rfl, fun _ _ => map_one _⟩
  mul_mem' := by
    rintro a b ⟨ha, ha', ha''⟩ ⟨hb, hb', hb''⟩
    exact ⟨Subgroup.mul_mem _ ha hb, by rw [Prod.fst_mul, ha', hb', one_mul],
      fun w hw => by rw [map_mul, ha'' w hw, hb'' w hw, one_mul]⟩
  inv_mem' := by
    rintro a ⟨ha, ha', ha''⟩
    exact ⟨Subgroup.inv_mem _ ha, by rw [Prod.fst_inv, ha', inv_one],
      fun w hw => by rw [map_inv, ha'' w hw, inv_one]⟩

lemma mem_blockKernel : u ∈ blockKernel S v ↔
    u ∈ localKernel S ∧ u.1 = 1 ∧ ∀ w : Place ℚ, w ≠ v → component K w u = 1 := Iff.rfl

lemma blockKernel_le_localKernel (S : Set (Row K)) (v : Place ℚ) :
    blockKernel S v ≤ localKernel S := fun _ h => h.1

instance DiagonalKernel.finiteAbove (K : Type) [Field K] [NumberField K] (v : Place ℚ) :
    Finite (Above K v) := finite_finitePlaceBelow_fibre (L := K) v

lemma component_eq_iff_above (v : Place ℚ) : component K v u = component K v t ↔
    ∀ w : Above K v, u.2 w.val = t.2 w.val := by
  constructor
  · intro h w
    apply Units.ext
    rw [← component_block v u w, ← component_block v t w, h]
  · intro h
    apply Units.ext
    apply (finitePlaceTensorRingEquivAboveAdic (K := ℚ) (L := K) v).injective
    funext w
    rw [component_block, component_block, h]

lemma component_eq_one_iff_above (v : Place ℚ) : component K v u = 1 ↔
    ∀ w : Above K v, u.2 w.val = 1 := by
  rw [← map_one (component K v), component_eq_iff_above]
  rfl

lemma finite_eq_one_off_block (hu : u ∈ blockKernel S v) (w : Place K)
    (hw : finitePlaceBelow (K := ℚ) w ≠ v) : u.2 w = 1 :=
  (component_eq_one_iff_above _).mp (hu.2.2 _ hw) ⟨w, rfl⟩

/-- The ordinary completion factors of a block. -/
def blockComponents (S : Set (Row K)) (v : Place ℚ) :
    blockKernel S v →* ∀ w : Above K v, (w.val.adicCompletion K)ˣ where
  toFun x w := x.val.2 w.val
  map_one' := rfl
  map_mul' _ _ := rfl

lemma continuous_blockComponents (S : Set (Row K)) (v : Place ℚ) :
    Continuous (blockComponents S v) := by
  apply continuous_pi
  intro w
  have hw : Continuous (fun x : FiniteIdeleGroup K => x w.val) := RestrictedProduct.continuous_eval _
  exact hw.comp (continuous_snd.comp continuous_subtype_val)

lemma injective_blockComponents (S : Set (Row K)) (v : Place ℚ) :
    Function.Injective (blockComponents S v) := by
  intro a b h
  apply Subtype.ext
  apply Prod.ext (a.property.2.1.trans b.property.2.1.symm)
  apply RestrictedProduct.ext
  intro w
  by_cases hw : finitePlaceBelow (K := ℚ) w = v
  · exact congrFun h ⟨w, hw⟩
  · exact (finite_eq_one_off_block a.property w hw).trans
      (finite_eq_one_off_block b.property w hw).symm

private lemma closed_row_kernel_aux {E : Type} [Field E] [NumberField E]
    (i : Emb E) (j : Emb K → K →ₐ[ℚ] E) (hj : ∀ τ, i.comp (j τ) = τ) (B : Row K) :
    IsClosed {u | ∀ w : Place ℚ, weightNorm (indicator B) w u = 1} := by
  convert isClosed_localRow_eq j B 1 using 1
  ext u
  constructor
  · intro h
    obtain ⟨a, ha, he⟩ := exists_localRow_eq i j hj (B := B) (u := u) (b := 1)
      (fun w => (h w).trans (map_one _).symm)
    have heq : a = 1 := Units.map_injective (f := i.toMonoidHom) i.injective
      (ha.trans (map_one _).symm)
    subst a
    exact he
  · intro h w
    rw [localRow_to_weightNorm i j hj (a := 1) h w, map_one, map_one]

lemma isClosed_row_kernel (B : Row K) :
    IsClosed {u | ∀ w : Place ℚ, weightNorm (indicator B) w u = 1} := by
  let E := normalClosure ℚ K ℂ
  let : NumberField E := NumberField.of_module_finite ℚ E
  let e := normalClosure.algHomEquiv ℚ K ℂ
  exact closed_row_kernel_aux E.val e.symm (fun τ => e.apply_symm_apply τ) B

theorem isCompact_blockKernel (S : Set (Row K)) (v : Place ℚ) :
    IsCompact (blockKernel S v : Set (IdeleGroup K)) := by
  let U := ({1} : Set (InfiniteIdeleGroup K)) ×ˢ
    (FiniteIdeleGroup.integralSubgroup (K := K) : Set (FiniteIdeleGroup K))
  let C := ⋂ B ∈ S, {u | ∀ w : Place ℚ, weightNorm (indicator B) w u = 1}
  let D := {u : IdeleGroup K | ∀ w : Place ℚ, w ≠ v → component K w u = 1}
  have he : (blockKernel S v : Set (IdeleGroup K)) = U ∩ C ∩ D := by
    ext u
    simp only [SetLike.mem_coe, mem_blockKernel, mem_localKernel, U, C, D,
      Set.mem_inter_iff, Set.mem_prod, Set.mem_singleton_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨⟨⟨h.2.1, h.1.1⟩, h.1.2⟩, h.2.2⟩,
      fun h => ⟨⟨h.1.1.2, h.1.2⟩, h.1.1.1, h.2⟩⟩
  have hU : IsCompact U := isCompact_singleton.prod FiniteIdeleGroup.isCompact_integralSubgroup
  have hC : IsClosed C := isClosed_iInter fun B => isClosed_iInter fun _ => isClosed_row_kernel B
  rw [he]
  apply (hU.inter_right hC).inter_right
  simp only [D, component_eq_one_iff_above, Set.ofPred_forall]
  apply isClosed_iInter
  intro w
  apply isClosed_iInter
  intro _
  apply isClosed_iInter
  intro t
  have ht : Continuous (fun x : FiniteIdeleGroup K => x t.val) := RestrictedProduct.continuous_eval _
  exact isClosed_eq (ht.comp continuous_snd) continuous_const

instance compactSpace_blockKernel (S : Set (Row K)) (v : Place ℚ) :
    CompactSpace (blockKernel S v) := isCompact_iff_compactSpace.mp (isCompact_blockKernel S v)

#print axioms injective_blockComponents
#print axioms isCompact_blockKernel
end TorsionFields.Geometry
