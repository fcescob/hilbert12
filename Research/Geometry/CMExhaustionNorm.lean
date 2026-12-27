import Research.Geometry.HalfRows

/-! Pullback of a row from an intermediate field computes the row on the
ordinary idèle norm. We keep the whole block of primes above a rational prime. -/
noncomputable section
namespace TorsionFields.Geometry
open IntermediateField TorsionFields.Rigidity.CM
open scoped Classical TensorProduct NumberField

namespace NormFiber

variable {F : Type} [Field F] [Algebra ℚ F] {E : Type} [Field E] [NumberField E]

/-- Evaluate a relative adèle at a rational place and a complex embedding. -/
private def eval (v : Place ℚ) (σ : F →ₐ[ℚ] ℂ) : RelativeAdeleRing ℚ F →ₐ[ℚ] Local v ℂ :=
  (Algebra.TensorProduct.map (AlgHom.id ℚ (v.adicCompletion ℚ)) σ).comp
    (relativeAdeleFiniteComponent (K := ℚ) (L := F) v)

private lemma eval_tmul (v : Place ℚ) (σ : F →ₐ[ℚ] ℂ)
    (a : NumberField.AdeleRing (𝓞 ℚ) ℚ) (x : F) :
    eval v σ (a ⊗ₜ[ℚ] x) = a.2 v ⊗ₜ[ℚ] σ x := by
  rw [eval, AlgHom.comp_apply, relativeAdeleFiniteComponent_tmul, Algebra.TensorProduct.map_tmul]
  rfl

variable [Algebra E ℂ]

private lemma eval_flatten_tmul [Algebra E F] [IsScalarTower ℚ E F] (v : Place ℚ)
    (σ : F →ₐ[E] ℂ) (b : RelativeAdeleRing ℚ E) (x : F) :
    eval v (σ.restrictScalars ℚ) (towerRelativeAdeleFlatten ℚ E F (b ⊗ₜ[E] x)) =
      eval v (IsScalarTower.toAlgHom ℚ E ℂ) b * ((1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] σ x) := by
  have h : eval v (σ.restrictScalars ℚ) (intermediateAdeleInclusion ℚ E F b) =
      eval v (IsScalarTower.toAlgHom ℚ E ℂ) b := by
    induction b using TensorProduct.inductionOn with
    | add b c hb hc => rw [map_add, map_add, map_add, hb, hc]
    | tmul a e =>
      rw [intermediateAdeleInclusion_tmul, eval_tmul, eval_tmul, AlgHom.restrictScalars_apply,
        σ.commutes]
      rfl
  rw [towerRelativeAdeleFlatten_tmul, map_mul, h, topFieldToOneStep_apply, eval_tmul]
  rfl

variable {K : Type} [Field K] [NumberField K] [Algebra E K]

/-- The determinant norm on the tower presentation splits over the extensions
of the given embedding of `E`. No normality of `K` over `E` is needed. -/
private lemma eval_tower_norm (v : Place ℚ) (x : TowerRelativeAdeleRing ℚ E K) :
    eval v (IsScalarTower.toAlgHom ℚ E ℂ) (Algebra.norm (RelativeAdeleRing ℚ E) x) =
      ∏ σ : K →ₐ[E] ℂ, eval v (σ.restrictScalars ℚ) (towerRelativeAdeleFlatten ℚ E K x) := by
  let M := normalClosure E K ℂ
  let : IsNormalClosure E K M := Algebra.IsAlgebraic.isNormalClosure_normalClosure
    fun _ => IsAlgClosed.splits _
  let : Normal E M := IsNormalClosure.normal (K := K)
  let : IsGalois E M := IsGalois.mk
  let j : K →ₐ[E] M := (normalClosure.algHomEquiv E K ℂ).symm IsAlgClosed.lift
  let : Algebra K M := j.toRingHom.toAlgebra
  let : IsScalarTower E K M := IsScalarTower.of_algHom j
  let i := eval v (M.val.restrictScalars ℚ)
  let p := towerRelativeAdeleFlatten ℚ E M
  have h := congrArg i (congrArg p
    (RelativeIdeleGroup.includeLeft_norm_eq_prod_scalarEmbeddings
      (M := M) (RelativeAdeleRing ℚ E) x))
  rw [map_prod, map_prod, Algebra.TensorProduct.includeLeft_apply] at h
  unfold i p at h
  rw [eval_flatten_tmul, map_one, ← Algebra.TensorProduct.one_def, mul_one] at h
  refine h.trans (Fintype.prod_equiv (normalClosure.algHomEquiv E K ℂ) _ _ fun f => ?_)
  clear h
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b k =>
    rw [RelativeIdeleGroup.scalarEmbedding_tmul, eval_flatten_tmul, eval_flatten_tmul]
    rfl

end NormFiber

variable {K : Type} [Field K] [NumberField K] (E : IntermediateField ℚ K)

/-- Embeddings over a chosen `i` are exactly the restriction fiber. -/
private def extensionFiberEquiv (i : Emb E) :
    let _ := i.toRingHom.toAlgebra
    (K →ₐ[E] ℂ) ≃ {σ : Emb K // restrictEmb E σ = i} :=
  let _ := i.toRingHom.toAlgebra
  { toFun := fun σ => ⟨σ.restrictScalars ℚ, AlgHom.ext fun x => σ.commutes x⟩
    invFun := fun σ => { σ.val.toRingHom with commutes' := fun x => DFunLike.congr_fun σ.property x }
    left_inv := fun _ => AlgHom.ext fun _ => rfl
    right_inv := fun _ => Subtype.ext (AlgHom.ext fun _ => rfl) }

/-- The value at `i` of the ordinary idèle norm is the product over all
extensions of `i` to `K`. -/
theorem atEmbedding_norm_eq_prod_extensions (i : Emb E) (v : Place ℚ) (t : IdeleGroup K) :
    atEmbedding v i (component E v (IdeleGroup.norm E K t)) =
      ∏ σ : {σ : Emb K // restrictEmb E σ = i}, atEmbedding v σ.val (component K v t) := by
  let : Algebra E ℂ := i.toRingHom.toAlgebra
  let e := (towerRelativeIdeleEquiv ℚ E K).trans (relativeIdeleBaseChangeMulEquiv (K := ℚ) (L := K))
  obtain ⟨a,rfl⟩ := e.surjective t
  have ht : IdeleGroup.norm E K (e a) = relativeIdeleBaseChangeMulEquiv
      (K := ℚ) (L := E) (TowerRelativeIdeleGroup.norm ℚ E K a) := by
    rw [towerRelativeIdeleBaseChangeMulEquiv_norm, IdeleGroup.norm, MonoidHom.comp_apply,
      MulEquiv.coe_toMonoidHom, show e a = _ from (relativeIdeleBaseChangeMulEquiv_tower ℚ E K a).symm,
      MulEquiv.symm_apply_apply]
  rw [ht]
  simp only [component, e, MulEquiv.trans_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.symm_apply_apply]
  apply Units.ext
  rw [Units.coe_prod]
  refine (NormFiber.eval_tower_norm (E := E) (K := K) v a.val).trans ?_
  exact Fintype.prod_equiv (extensionFiberEquiv E i) _ _ fun _ => rfl

/-- Pullback of an integral embedding weight is composition with the genuine
idèle norm, before imposing any diagonal condition. -/
theorem weightNorm_restrictEmb (n : Emb E → ℤ) (v : Place ℚ) (t : IdeleGroup K) :
    weightNorm (n ∘ restrictEmb E) v t = weightNorm n v (IdeleGroup.norm E K t) := by
  simp only [weightNorm, MonoidHom.coe_mk, OneHom.coe_mk, character]
  rw [← Fintype.prod_fiberwise (restrictEmb E)]
  refine Fintype.prod_congr _ _ fun i => ?_
  rw [atEmbedding_norm_eq_prod_extensions, ← Finset.prod_zpow]
  refine Fintype.prod_congr _ _ fun σ => ?_
  rw [Function.comp_apply, σ.property]

theorem diagonal_restrictEmb (Φ : Row E) :
    diagonal (indicator (restrictEmb E ⁻¹' Φ)) =
      (diagonal (indicator Φ)).comap (IdeleGroup.norm E K) := by
  ext t
  change (∃ b, ∀ v, weightNorm (indicator Φ ∘ restrictEmb E) v t = diag v b) ↔ _
  simp only [weightNorm_restrictEmb]
  rfl

variable [Algebra K ℂ]

/-- The idelic norm-pullback description in the fixed ambient maximal
abelian extension of `K`. -/
theorem rowField_restrictEmb (Φ : Row E) :
    rowField (restrictEmb E ⁻¹' Φ) = IntermediateField.lift (F := KAb K)
      (fixedField (((diagonal (indicator Φ)).comap (IdeleGroup.norm E K)).map (recK K))) := by
  rw [rowField, diagonal_restrictEmb]

/-- A single CM row uses the idelic norm to the actual greatest CM subfield. -/
theorem HalfRow.rowField_norm_pullback {B : Row K} (hB : HalfRow B) :
    NumberField.IsCMField (evenField K) ∧ ∃ Φ : Row (evenField K), IsHalf (cc • ·) Φ ∧
      B = restrictEmb (evenField K) ⁻¹' Φ ∧
      rowField B = IntermediateField.lift (F := KAb K)
        (fixedField (((diagonal (indicator Φ)).comap (IdeleGroup.norm (evenField K) K)).map (recK K))) := by
  obtain ⟨Φ,hΦ,rfl⟩ := hB.descends
  exact ⟨hB.isCMField,Φ,hΦ,rfl,rowField_restrictEmb _ Φ⟩

#print axioms atEmbedding_norm_eq_prod_extensions
#print axioms weightNorm_restrictEmb
#print axioms diagonal_restrictEmb
#print axioms rowField_restrictEmb
#print axioms HalfRow.rowField_norm_pullback
end TorsionFields.Geometry
