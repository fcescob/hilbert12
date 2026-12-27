import Research.Geometry.Statement

noncomputable section
namespace TorsionFields.Geometry
open IntermediateField TorsionFields.Rigidity.CM
open scoped Classical TensorProduct NumberField

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]

/-- The determinant norm after base change, with the embeddings indexed in ℂ. -/
private theorem scalar_norm_product (A : Type) [Field A] [Algebra ℚ A] (x : A ⊗[ℚ] K) :
    Algebra.norm A x ⊗ₜ[ℚ] (1 : ℂ) =
      ∏ τ : Emb K, Algebra.TensorProduct.map (AlgHom.id ℚ A) τ x := by
  let M := normalClosure ℚ K ℂ
  let : IsNormalClosure ℚ K M := Algebra.IsAlgebraic.isNormalClosure_normalClosure
    fun _ => IsAlgClosed.splits _
  let : Normal ℚ M := IsNormalClosure.normal (K := K)
  let : IsGalois ℚ M := IsGalois.mk
  let i := Algebra.TensorProduct.map (AlgHom.id ℚ A) M.val
  have h := congrArg i (RelativeIdeleGroup.includeLeft_norm_eq_prod_scalarEmbeddings
    (M := M) A x)
  rw [map_prod, Algebra.TensorProduct.includeLeft_apply] at h
  simp only [i, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one] at h
  refine h.trans (Fintype.prod_equiv (normalClosure.algHomEquiv ℚ K ℂ) _ _ fun f => ?_)
  clear h
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a t =>
    rw [RelativeIdeleGroup.scalarEmbedding_tmul, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.map_tmul]
    rfl

/-- On the full row the product over embeddings is the ordinary idelic norm. -/
theorem weightNorm_univ (t : IdeleGroup K) (v : Place ℚ) :
    weightNorm (indicator (Set.univ : Row K)) v t =
      localIdeleInclusion (L := ℂ) v (IdeleGroup.finiteComponent v (IdeleGroup.norm ℚ K t)) := by
  change character _ _ = _
  rw [IdeleGroup.norm, MonoidHom.comp_apply, RelativeIdeleGroup.finiteComponent_norm]
  apply Units.ext
  simp only [character, indicator, Set.mem_univ, ite_true, zpow_one, Units.coe_prod]
  exact (scalar_norm_product (v.adicCompletion ℚ) (component K v t).val).symm

/-- A single rational principal idèle agrees with all the finite components. -/
def FinitePrincipal (a : IdeleGroup ℚ) : Prop :=
  ∃ q : ℚˣ, a.2 = (IdeleGroup.principalIdele ℚ q).2

private lemma contract_scalar {A : Type} [Field A] [Algebra ℚ A] (f : ℂ →ₗ[ℚ] ℚ)
    (hf : f 1 = 1) {x : A} {b : ℂ} (h : x ⊗ₜ[ℚ] (1 : ℂ) = (1 : A) ⊗ₜ[ℚ] b) :
    x = algebraMap ℚ A (f b) := by
  have e := congrArg (TensorProduct.rid ℚ A) (congrArg
    (TensorProduct.map (LinearMap.id : A →ₗ[ℚ] A) f) h)
  simpa only [TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.rid_tmul,
    hf, one_smul, Algebra.algebraMap_eq_smul_one] using e

/-- Contracting the complex tensor factor with the *same* rational linear retraction
at every place recovers one rational scalar, not a family of local scalars. -/
theorem diagonal_univ_iff (t : IdeleGroup K) :
    t ∈ diagonal (indicator (Set.univ : Row K)) ↔ FinitePrincipal (IdeleGroup.norm ℚ K t) := by
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨f,hf⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr (algebraMap ℚ ℂ).injective)
    have hf1 : f 1 = 1 := by
      simpa only [LinearMap.comp_apply, Algebra.linearMap_apply, map_one, LinearMap.id_apply]
        using DFunLike.congr_fun hf 1
    have he (v : Place ℚ) : (IdeleGroup.finiteComponent v (IdeleGroup.norm ℚ K t)).val =
        algebraMap ℚ (v.adicCompletion ℚ) (f b.val) := by
      apply contract_scalar f hf1
      exact congrArg Units.val ((weightNorm_univ t v).symm.trans (hb v))
    have hne : f b.val ≠ 0 := by
      let v := RayClass.rationalPrime ⟨2,Nat.prime_two⟩
      intro hz
      exact (IdeleGroup.finiteComponent v (IdeleGroup.norm ℚ K t)).ne_zero
        ((he v).trans (hz ▸ map_zero _))
    refine ⟨Units.mk0 (f b.val) hne, ?_⟩
    apply RestrictedProduct.ext
    intro v
    exact Units.ext (he v)
  · rintro ⟨q,hq⟩
    refine ⟨Units.map (algebraMap ℚ ℂ) q, fun v => ?_⟩
    rw [weightNorm_univ, IdeleGroup.finiteComponent_apply, hq]
    apply Units.ext
    change algebraMap ℚ (v.adicCompletion ℚ) q.val ⊗ₜ[ℚ] (1 : ℂ) =
      (1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] algebraMap ℚ ℂ q.val
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]

#print axioms diagonal_univ_iff
end TorsionFields.Geometry
