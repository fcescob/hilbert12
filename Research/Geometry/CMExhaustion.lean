import Research.Geometry.CyclotomicIdeles
import Research.Geometry.DiagonalKernelDescent
import Research.Geometry.CMExhaustionNorm

/-! The sign of the principal norm in a single CM row, and its consequence
for the action of arithmetic reciprocity on every cyclotomic level. -/
noncomputable section
namespace TorsionFields.Geometry
open IntermediateField NumberField TorsionFields.Rigidity.CM
open GlobalClassFieldTheory.Reciprocity RayClass
open scoped Classical TensorProduct Pointwise IsMulCommutative ComplexConjugate

variable {K : Type} [Field K] [NumberField K] {B : Row K}

private theorem HalfRow.half_translate (hB : HalfRow B) (g : Aut) : IsHalf (cc • ·) (g • B) := by
  intro τ
  simp only [Set.mem_smul_set_iff_inv_smul_mem]
  simpa only [MulAut.conj_apply, inv_inv, mul_smul, smul_inv_smul] using hB g⁻¹ (g⁻¹ • τ)

theorem HalfRow.isTotallyComplex (hB : HalfRow B) : IsTotallyComplex K := by
  refine ⟨fun w => ?_⟩
  rw [← InfinitePlace.mk_embedding w, InfinitePlace.isComplex_mk_iff]
  intro h
  exact (hB.half_translate 1).free w.embedding.toRatAlgHom
    (AlgHom.ext fun x => DFunLike.congr_fun (ComplexEmbedding.isReal_iff.mp h) x)

/-- At every conjugate of the diagonal witness, multiplication by the complex
conjugate gives the same positive rational generator of the finite norm. -/
theorem HalfRow.positive_norm_witness (hB : HalfRow B) {t : IdeleGroup K} {b : ℂˣ}
    (hb : ∀ v, weightNorm (indicator B) v t = diag v b) :
    ∃ q : ℚˣ, (IdeleGroup.norm ℚ K t).2 = (IdeleGroup.principalIdele ℚ q).2 ∧
      0 < q.val ∧ ∀ g : Aut, g b.val * conj (g b.val) = (q.val : ℂ) := by
  let : Algebra K ℂ := (IsAlgClosed.lift : Emb K).toRingHom.toAlgebra
  obtain ⟨q,hq⟩ := (diagonal_univ_iff t).mp (hB.diagonal_le_univ ⟨b,hb⟩)
  let v := rationalPrime ⟨2,Nat.prime_two⟩
  have hfull : weightNorm (indicator (Set.univ : Row K)) v t = diag v (Units.map (algebraMap ℚ ℂ) q) := by
    rw [weightNorm_univ, IdeleGroup.finiteComponent_apply, hq]
    apply Units.ext
    change algebraMap ℚ (v.adicCompletion ℚ) q.val ⊗ₜ[ℚ] (1 : ℂ) =
      (1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] algebraMap ℚ ℂ q.val
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  have hall (g : Aut) : g b.val * conj (g b.val) = (q.val : ℂ) := by
    have he : indicator (Set.univ : Row K) = indicator (g • B) + indicator (cc • (g • B)) := by
      funext τ
      simpa only [Pi.add_apply, indicator, Set.mem_univ, ite_true,
        Set.mem_smul_set_iff_inv_smul_mem, inv_eq_of_mul_eq_one_right cc_mul]
        using ((hB.half_translate g).pair τ).symm
    have h := hfull
    rw [he, weightNorm_add, ← tensorAut_weightNorm_indicator cc,
      ← tensorAut_weightNorm_indicator g, hb, tensorAut_diag, tensorAut_diag, ← map_mul] at h
    exact congrArg Units.val (diag_injective v h)
  refine ⟨q,hq,?_,hall⟩
  have h := hall 1
  change b.val * conj b.val = (q.val : ℂ) at h
  rw [Complex.mul_conj, ← Complex.ofReal_ratCast, Complex.ofReal_inj] at h
  have hp : (0 : ℝ) < q.val := h ▸ Complex.normSq_pos.mpr b.ne_zero
  exact_mod_cast hp

/-- The archimedean norm contributes no sign: every place over the real
place is complex. -/
private theorem norm_narrow [IsTotallyComplex K] (t : IdeleGroup K) :
    (IdeleGroup.norm ℚ K t).1 ∈ narrowInfiniteCongruenceSubgroup := by
  rw [mem_narrowInfiniteCongruenceSubgroup_iff]
  intro v
  rw [← IdeleGroup.infiniteComponent_apply, IdeleGroup.infiniteComponent_norm_eq_prod]
  apply Subgroup.prod_mem
  intro w _
  rw [mem_infinitePositiveSubgroup_iff]
  intro hv
  exact infinitePlace_normUnits_real_complex_pos (K := ℚ) (K' := K) v w.val w.property hv
    (IsTotallyComplex.isComplex w.val) (IdeleGroup.infiniteComponent w.val t)

attribute [local instance] cyclotomicRat cyclotomicRatAbelian

/-- Remove the positive principal idèle, then use the real local Artin map
on the remaining positive infinite component. -/
private theorem rationalCyclo_of_positive (a : IdeleGroup ℚ) (ha : a.1 ∈ narrowInfiniteCongruenceSubgroup)
    {q : ℚˣ} (hq : a.2 = (IdeleGroup.principalIdele ℚ q).2) (hp : 0 < q.val)
    (n : ℕ) [NeZero n] : rationalCyclo n a = 1 := by
  let r := a / IdeleGroup.principalIdele ℚ q
  have hr : r.2 = 1 := div_eq_one.mpr hq
  have hpos : r.1 ∈ narrowInfiniteCongruenceSubgroup :=
    narrowInfiniteCongruenceSubgroup.div_mem ha ((principalIdele_infinite_mem_iff_pos q).mpr hp)
  have he : rationalCyclo n r = rationalCyclo n a := by
    unfold r
    rw [map_div, rationalCyclo, globalArtinMonoidHom_principalIdele, div_one]
  rw [← he, rationalCyclo, globalArtinMonoidHom_apply]
  refine (congrArg₂ (· * ·) (Fintype.prod_eq_one _ fun v => ?_)
    (finprod_eq_one_of_forall_eq_one fun v => ?_)).trans (one_mul _)
  · apply chosenInfinitePlaceArtinMonoidHom_eq_one_of_real_pos _ (rationalInfinitePlace_isReal v)
    exact (mem_infinitePositiveSubgroup_iff v _).mp
      ((mem_narrowInfiniteCongruenceSubgroup_iff _).mp hpos v) (rationalInfinitePlace_isReal v)
  · rw [IdeleGroup.finiteComponent_apply, hr]
    exact map_one _

variable [Algebra K ℂ]

/-- The CM diagonal test forces arithmetic reciprocity to fix the roots
of unity themselves, not just their traces. -/
theorem HalfRow.recK_fixes_roots (hB : HalfRow B) {t : IdeleGroup K}
    (ht : t ∈ diagonal (indicator B)) (x : KAb K) (hx : IsOfFinOrder x) : recK K t x = x := by
  let : IsTotallyComplex K := hB.isTotallyComplex
  obtain ⟨b,hb⟩ := ht
  obtain ⟨q,hq,hp,_⟩ := hB.positive_norm_witness hb
  obtain ⟨n,hn,hxn⟩ := isOfFinOrder_iff_pow_eq_one.mp hx
  let : NeZero n := ⟨hn.ne'⟩
  obtain ⟨j,hj⟩ := cyclotomic_layer K n
  have hz := IsCyclotomicExtension.zeta_spec n ℚ (CyclotomicField n ℚ)
  obtain ⟨k,_,hk⟩ := (hz.map_of_injective j.injective).eq_pow_of_pow_eq_one hxn
  change (infiniteGlobalArtinMonoidHom K (KAb K) t).symm x = x
  have hx' := (map_pow j (IsCyclotomicExtension.zeta n ℚ (CyclotomicField n ℚ)) k).trans hk
  rw [AlgEquiv.symm_apply_eq, ← hx', hj, rationalCyclo_of_positive _ (norm_narrow t) hq hp]
  rfl

/-- The field cut out by any single half row contains the full cyclotomic
compositum over the ground field. -/
theorem HalfRow.cyclotomic_le_rowField (hB : HalfRow B) :
    IntermediateField.adjoin K {z : ℂ | IsOfFinOrder z} ≤ rowField B := by
  apply adjoin_le_iff.mpr
  intro z hz
  let x : KAb K := ⟨z,torsion_mem_KAb hz⟩
  have hx : IsOfFinOrder x := by
    obtain ⟨n,hn,he⟩ := isOfFinOrder_iff_pow_eq_one.mp hz
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,Subtype.ext he⟩
  apply (mem_lift x).mpr
  apply (mem_fixedField_iff _ _).mpr
  rintro _ ⟨t,ht,rfl⟩
  exact hB.recK_fixes_roots ht x hx

#print axioms HalfRow.positive_norm_witness
#print axioms HalfRow.recK_fixes_roots
#print axioms HalfRow.cyclotomic_le_rowField
end TorsionFields.Geometry
