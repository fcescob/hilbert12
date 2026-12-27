import Research.Geometry.WeiBase

/-! A CM type on idèles extended from the maximal real subfield gives the
ordinary rational norm of the original idèle, with each embedding used once. -/
noncomputable section
namespace TorsionFields.Geometry.Wei
open NumberField TorsionFields.Rigidity.CM
open scoped Classical TensorProduct

variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]

section Extension
variable [Algebra E K]

/-- Extension acts on a rational-place block by extending the field factor. -/
theorem component_extension (K : Type) [Field K] [NumberField K] [Algebra E K]
    (v : Place ℚ) (s : IdeleGroup E) :
    component K v (IdeleGroup.extension E K s) =
      Units.map (Algebra.TensorProduct.map (AlgHom.id ℚ (v.adicCompletion ℚ))
        (IsScalarTower.toAlgHom ℚ E K)).toMonoidHom (component E v s) := by
  obtain ⟨a,rfl⟩ := (relativeIdeleBaseChangeMulEquiv (K := ℚ) (L := E)).surjective s
  rw [IdeleGroup.extension, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    ← towerRelativeIdeleBaseChangeMulEquiv_includeLeft, relativeIdeleBaseChangeMulEquiv_tower]
  simp only [component, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
  apply Units.ext
  change relativeAdeleFiniteComponent v (towerRelativeAdeleFlatten ℚ E K (a.val ⊗ₜ[E] (1 : K))) =
    Algebra.TensorProduct.map (AlgHom.id ℚ (v.adicCompletion ℚ)) (IsScalarTower.toAlgHom ℚ E K)
      (relativeAdeleFiniteComponent v a.val)
  rw [towerRelativeAdeleFlatten_tmul, map_one, mul_one]
  induction a.val using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b e =>
    rw [intermediateAdeleInclusion_tmul, relativeAdeleFiniteComponent_tmul,
      relativeAdeleFiniteComponent_tmul, Algebra.TensorProduct.map_tmul]
    rfl

/-- Evaluation after idèle extension is evaluation at the restricted embedding. -/
theorem atEmbedding_extension (τ : Emb K) (v : Place ℚ) (s : IdeleGroup E) :
    atEmbedding v τ (component K v (IdeleGroup.extension E K s)) =
      atEmbedding v (τ.comp (IsScalarTower.toAlgHom ℚ E K)) (component E v s) := by
  rw [component_extension]
  apply Units.ext
  let f := AlgHom.id ℚ (v.adicCompletion ℚ)
  exact DFunLike.congr_fun
    (Algebra.TensorProduct.map_comp f f τ (IsScalarTower.toAlgHom ℚ E K)).symm
    (component E v s).val

end Extension

variable [IsCMField K] {B : Row K}

/-- A CM type restricts bijectively to the real embeddings of the maximal
real subfield. Surjectivity uses conjugation and injectivity uses the degree. -/
theorem restrict_bijective (hB : HalfRow B) :
    Function.Bijective (fun τ : B => τ.val.comp (IsScalarTower.toAlgHom ℚ (Plus K) K)) := by
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  constructor
  · intro i
    let j := IsScalarTower.toAlgHom ℚ (Plus K) K
    let σ : Emb K := IsAlgClosed.lift
    obtain ⟨g,rfl⟩ := MulAction.exists_smul_eq Aut (σ.comp j) i
    by_cases h : g • σ ∈ B
    · exact ⟨⟨g • σ,h⟩,rfl⟩
    refine ⟨⟨cc • g • σ,(hB.isHalf _).mpr h⟩,AlgHom.ext fun x => ?_⟩
    exact DFunLike.congr_fun (ComplexEmbedding.isReal_iff.mp
      (IsTotallyReal.complexEmbedding_isReal (g • σ.comp j).toRingHom)) x
  · rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    apply hB.isHalf.ncard (fun τ => by rw [← mul_smul, cc_mul, one_smul])
    rw [AlgHom.card, AlgHom.card, ← Module.finrank_mul_finrank ℚ (Plus K) K,
      Algebra.IsQuadraticExtension.finrank_eq_two (Plus K) K, mul_comm]

theorem weightNorm_extension (hB : HalfRow B) (v : Place ℚ) (s : IdeleGroup (Plus K)) :
    weightNorm (indicator B) v (IdeleGroup.extension (Plus K) K s) =
      weightNorm (indicator (Set.univ : Row (Plus K))) v s := by
  simp only [weightNorm, MonoidHom.coe_mk, OneHom.coe_mk, character]
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun τ => τ ∈ B)]
  have he : (∏ τ : {τ : Emb K // τ ∉ B},
      atEmbedding v τ.val (component K v (IdeleGroup.extension (Plus K) K s)) ^
        indicator B τ.val) = 1 := by
    apply Finset.prod_eq_one
    intro τ _
    simp [indicator, τ.property]
  rw [he, mul_one]
  refine Fintype.prod_bijective _ (restrict_bijective hB) _ _ fun τ => ?_
  simp [indicator, τ.property, atEmbedding_extension]

/-- The diagonal condition on the transferred idèle is independent of the
chosen CM type and asks only for a principal finite rational norm. -/
theorem extension_mem_diagonal_iff (hB : HalfRow B) (s : IdeleGroup (Plus K)) :
    IdeleGroup.extension (Plus K) K s ∈ diagonal (indicator B) ↔
      FinitePrincipal (IdeleGroup.norm ℚ (Plus K) s) := by
  let : Algebra (Plus K) ℂ := (IsAlgClosed.lift : Emb (Plus K)).toRingHom.toAlgebra
  rw [← diagonal_univ_iff]
  change (∃ b, ∀ v, weightNorm (indicator B) v (IdeleGroup.extension (Plus K) K s) = diag v b) ↔ _
  simp only [weightNorm_extension hB]
  rfl

#print axioms component_extension
#print axioms atEmbedding_extension
#print axioms restrict_bijective
#print axioms weightNorm_extension
#print axioms extension_mem_diagonal_iff
end TorsionFields.Geometry.Wei
