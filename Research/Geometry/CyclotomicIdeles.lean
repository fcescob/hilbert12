import Research.Geometry.CyclotomicTower

noncomputable section
namespace TorsionFields.Geometry
open IntermediateField TorsionFields.Rigidity.CM GlobalClassFieldTheory.Reciprocity
open scoped Classical IsMulCommutative

private lemma trace_fiber {L : Type} [Field L] {x y : L} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : y + y⁻¹ = x + x⁻¹) : y = x ∨ y = x⁻¹ := by
  have he : (y - x) * (y * x - 1) = 0 := by
    field_simp at h
    linear_combination h
  exact (mul_eq_zero.mp he).imp sub_eq_zero.mp fun e =>
    eq_inv_of_mul_eq_one_left (sub_eq_zero.mp e)

/-- Looking also at products of roots rules out mixing the two choices of sign. -/
private lemma trace_action_iff {F L : Type} [Field F] [Field L] [Algebra F L] (σ : Gal(L/F)) :
    (∀ x : L, IsOfFinOrder x → σ (x + x⁻¹) = x + x⁻¹) ↔
      (∀ x : L, IsOfFinOrder x → σ x = x) ∨ (∀ x : L, IsOfFinOrder x → σ x = x⁻¹) := by
  constructor
  · intro h
    have hor (x : L) (hx : IsOfFinOrder x) : σ x = x ∨ σ x = x⁻¹ := by
      apply trace_fiber hx.isUnit.ne_zero ((map_ne_zero σ).mpr hx.isUnit.ne_zero)
      rw [← map_inv₀, ← map_add, h x hx]
    by_cases hfix : ∀ x : L, IsOfFinOrder x → σ x = x
    · exact Or.inl hfix
    right
    push Not at hfix
    obtain ⟨x,hx,hne⟩ := hfix
    intro y hy
    rcases hor y hy with hfy | hiy
    · rcases hor (x * y) (hx.mul hy) with hxy | hxy
      · rw [map_mul, hfy] at hxy
        exact (hne (mul_right_cancel₀ hy.isUnit.ne_zero hxy)).elim
      · rw [map_mul, (hor x hx).resolve_left hne, mul_inv] at hxy
        exact mul_left_cancel₀ (inv_ne_zero hx.isUnit.ne_zero) hxy
    · exact hiy
  · rintro (h | h) x hx
    · rw [map_add, map_inv₀, h x hx]
    · rw [map_add, map_inv₀, h x hx, inv_inv, add_comm]

variable {K : Type} [Field K] [Algebra K ℂ]

private def traceField (K : Type) [Field K] [Algebra K ℂ] : IntermediateField K (KAb K) :=
  adjoin K {z | ∃ x : KAb K, IsOfFinOrder x ∧ z = x + x⁻¹}

private lemma fixing_traceField (σ : Gal(KAb K/K)) :
    σ ∈ (traceField K).fixingSubgroup ↔
      ∀ x : KAb K, IsOfFinOrder x → σ (x + x⁻¹) = x + x⁻¹ := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · exact fun h x hx => h _ (subset_adjoin K _ ⟨x,hx,rfl⟩)
  · intro h z hz
    refine adjoin_induction K (p := fun y _ => σ y = y) ?_ σ.commutes ?_ ?_ ?_ hz
    · rintro _ ⟨x,hx,rfl⟩
      exact h x hx
    · intro x y _ _ hx hy
      rw [map_add,hx,hy]
    · intro x _ hx
      rw [map_inv₀,hx]
    · intro x y _ _ hx hy
      rw [map_mul,hx,hy]

variable [NumberField K]

private lemma lift_traceField : IntermediateField.lift (traceField K) = realCyclotomic K := by
  rw [IntermediateField.lift, traceField, adjoin_map, realCyclotomic]
  congr 1
  ext z
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    refine ⟨(KAb K).val x, ?_, by rw [map_add,map_inv₀]⟩
    obtain ⟨n,hn,he⟩ := isOfFinOrder_iff_pow_eq_one.mp hx
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,by rw [← map_pow,he,map_one]⟩
  · rintro ⟨x,hx,rfl⟩
    let y : KAb K := ⟨x, torsion_mem_KAb hx⟩
    have hy : IsOfFinOrder y := by
      obtain ⟨n,hn,he⟩ := isOfFinOrder_iff_pow_eq_one.mp hx
      exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,Subtype.ext he⟩
    exact ⟨_,⟨y,hy,rfl⟩,rfl⟩

/-- The diagonal test for the full row is equivalent to fixing every torsion
trace under arithmetic idelic reciprocity. -/
theorem diagonal_univ_iff_recK_fixes (t : IdeleGroup K) :
    t ∈ diagonal (indicator (Set.univ : Row K)) ↔
      ∀ x : KAb K, IsOfFinOrder x → recK K t (x + x⁻¹) = x + x⁻¹ := by
  rw [diagonal_univ_iff, finitePrincipal_norm_iff, ← trace_action_iff]
  refine forall_congr' fun x => forall_congr' fun _ => ?_
  let σ := infiniteGlobalArtinMonoidHom K (KAb K) t
  change σ (x + x⁻¹) = x + x⁻¹ ↔ σ.symm (x + x⁻¹) = x + x⁻¹
  rw [AlgEquiv.symm_apply_eq, eq_comm]

/-- The field from the constant row is the real cyclotomic compositum over `K`. -/
theorem norm_field (K : Type) [Field K] [NumberField K] [Algebra K ℂ] :
    rowField (Set.univ : Row K) = realCyclotomic K := by
  have he : (diagonal (indicator (Set.univ : Row K))).map (recK K) =
      (traceField K).fixingSubgroup := by
    ext σ
    rw [Subgroup.mem_map, fixing_traceField]
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact (diagonal_univ_iff_recK_fixes t).mp ht
    · obtain ⟨t,rfl⟩ := recK_surjective σ
      exact fun h => ⟨t,(diagonal_univ_iff_recK_fixes t).mpr h,rfl⟩
  rw [rowField, he, InfiniteGalois.fixedField_fixingSubgroup, lift_traceField]

#print axioms diagonal_univ_iff_recK_fixes
#print axioms norm_field
end TorsionFields.Geometry
