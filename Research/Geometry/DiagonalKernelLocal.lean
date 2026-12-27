import Research.Geometry.RowMonomials

noncomputable section
namespace TorsionFields.Geometry
open TorsionFields.Rigidity.CM
open scoped Classical TensorProduct NumberField

variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]

/-- The tensor component is the complete block of ordinary finite components. -/
theorem component_block (v : Place ℚ) (u : IdeleGroup K)
    (w : {w : Place K // finitePlaceBelow (K := ℚ) w = v}) :
    finitePlaceTensorRingEquivAboveAdic (K := ℚ) (L := K) v (component K v u).val w =
      (u.2 w.val).val := by
  obtain ⟨w,rfl⟩ := w
  let e := relativeIdeleBaseChangeMulEquiv (K := ℚ) (L := K)
  obtain ⟨a,rfl⟩ := e.surjective u
  simp only [component, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, e,
    MulEquiv.symm_apply_apply, relativeIdeleBaseChangeMulEquiv_finite,
    relativeFiniteIdeleToFiniteIdele_apply, relativeFiniteTensorPiMulEquiv_apply,
    finitePlaceTensorUnitsEquivAboveAdic_coe]
  rfl

theorem component_eq_of_finite_eq (v : Place ℚ) {u t : IdeleGroup K} (h : u.2 = t.2) :
    component K v u = component K v t := by
  apply Units.ext
  apply (finitePlaceTensorRingEquivAboveAdic (K := ℚ) (L := K) v).injective
  funext w
  rw [component_block, component_block, h]

theorem principalSubgroup_le_diagonal (n : Emb K → ℤ) :
    IdeleGroup.principalSubgroup K ≤ diagonal n := by
  rintro _ ⟨a,rfl⟩
  refine ⟨character (fun τ : Emb K => Units.map τ.toMonoidHom a) n, fun v => ?_⟩
  have he (τ : Emb K) : atEmbedding v τ (component K v (IdeleGroup.principalIdele K a)) =
      diag v (Units.map τ.toMonoidHom a) := by
    rw [← relativeIdeleBaseChangeMulEquiv_principalIdele (K := ℚ), component,
      MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply,
      RelativeIdeleGroup.finiteComponent_principalIdele]
    apply Units.ext
    exact Algebra.TensorProduct.map_tmul (AlgHom.id ℚ (v.adicCompletion ℚ)) τ 1 a.val
  simp only [weightNorm, MonoidHom.coe_mk, OneHom.coe_mk, character, he, map_prod, map_zpow]

theorem mem_diagonal_of_finite_one (n : Emb K → ℤ) (u : IdeleGroup K) (h : u.2 = 1) :
    u ∈ diagonal n := by
  refine ⟨1, fun v => ?_⟩
  have he : component K v u = 1 := (component_eq_of_finite_eq v (t := 1) h).trans (map_one _)
  simp [weightNorm, character, he]

namespace DiagonalKernel

abbrev Above (E : Type) [Field E] [NumberField E] (v : Place ℚ) :=
  {w : Place E // finitePlaceBelow (K := ℚ) w = v}

/-- Passage to a finite splitting field followed by a single ordinary completion. -/
def projection (v : Place ℚ) (w : Above E v) : Local v E →+* w.val.adicCompletion E :=
  (Pi.evalRingHom (fun t : Above E v => t.val.adicCompletion E) w).comp
    (finitePlaceTensorRingEquivAboveAdic (K := ℚ) (L := E) v).toRingHom

lemma projection_tmul (v : Place ℚ) (w : Above E v) (x : v.adicCompletion ℚ) (a : E) :
    projection v w (x ⊗ₜ[ℚ] a) = finitePlaceAdicCompletionMap ℚ E v w x *
      algebraMap E (w.val.adicCompletion E) a :=
  finitePlaceTensorRingEquivAboveAdic_tmul v w x a

lemma projection_tmul_one (v : Place ℚ) (w : Above E v) (a : E) :
    projection v w ((1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] a) = algebraMap E (w.val.adicCompletion E) a :=
  finitePlaceTensorRingEquivAboveAdic_tmul_one v w a

private theorem continuous_component_projection (v : Place ℚ) (w : Above E v) (τ : K →ₐ[ℚ] E) :
    Continuous (fun u : IdeleGroup K => projection v w
      (Algebra.TensorProduct.map (AlgHom.id ℚ (v.adicCompletion ℚ)) τ (component K v u).val)) := by
  let A := v.adicCompletion ℚ
  let : NontriviallyNormedField A := NontriviallyNormedField.ofNormNeOne (by
    obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible (v.adicCompletionIntegers ℚ)
    exact ⟨(π : v.adicCompletion ℚ),fun h => hπ.ne_zero (Subtype.ext h),
      ne_of_lt (RayClass.local_irreducible_norm_lt_one v hπ)⟩)
  let : ∀ t : Above K v, Algebra A (t.val.adicCompletion K) :=
    fun t => (finitePlaceAdicCompletionMap ℚ K v t).toAlgebra
  let : ∀ t : Above K v, ContinuousSMul A (t.val.adicCompletion K) :=
    fun t => continuousSMul_of_algebraMap _ _ (finitePlaceAdicCompletionMap_continuous ℚ K v t)
  let : Algebra A (w.val.adicCompletion E) := (finitePlaceAdicCompletionMap ℚ E v w).toAlgebra
  let : ContinuousSMul A (w.val.adicCompletion E) :=
    continuousSMul_of_algebraMap _ _ (finitePlaceAdicCompletionMap_continuous ℚ E v w)
  let P := ∀ t : Above K v, t.val.adicCompletion K
  let e : Local v K ≃ₐ[A] P := AlgEquiv.ofRingEquiv
    (f := finitePlaceTensorRingEquivAboveAdic (K := ℚ) (L := K) v) (by
      intro x
      funext t
      rw [Algebra.TensorProduct.algebraMap_apply, finitePlaceTensorRingEquivAboveAdic_tmul,
        map_one, mul_one]
      rfl)
  let : FiniteDimensional A P := FiniteDimensional.of_surjective e.toLinearMap e.surjective
  let p : Local v E →ₐ[A] w.val.adicCompletion E :=
    { projection v w with
      commutes' := fun x => by
        change projection v w (x ⊗ₜ[ℚ] (1 : E)) = _
        rw [projection_tmul, map_one, mul_one]
        rfl }
  let f := (p.comp (Algebra.TensorProduct.map (AlgHom.id A A) τ)).comp e.symm.toAlgHom
  have h : Continuous (fun u : IdeleGroup K => e (component K v u).val) := by
    apply continuous_pi
    intro t
    have ht : Continuous (fun x : FiniteIdeleGroup K => x t.val) := RestrictedProduct.continuous_eval _
    have ht' : Continuous (fun u : IdeleGroup K => (u.2 t.val).val) :=
      (Units.continuous_val.comp ht).comp continuous_snd
    exact ht'.congr fun u => (component_block v u t).symm
  apply (f.toLinearMap.continuous_of_finiteDimensional.comp h).congr
  intro u
  change p (Algebra.TensorProduct.map (AlgHom.id A A) τ (e.symm (e (component K v u).val))) = _
  rw [e.symm_apply_apply]
  rfl

/-- A row monomial computed before extending scalars from a splitting field to ℂ. -/
def localRow (j : Emb K → K →ₐ[ℚ] E) (B : Row K) (v : Place ℚ) : IdeleGroup K →* Local v E where
  toFun u := ∏ τ : Emb K, if τ ∈ B then
    Algebra.TensorProduct.map (AlgHom.id ℚ (v.adicCompletion ℚ)) (j τ) (component K v u).val else 1
  map_one' := by simp
  map_mul' x y := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun τ _ => ?_
    split <;> simp

lemma continuous_localRow_projection (j : Emb K → K →ₐ[ℚ] E) (B : Row K)
    (v : Place ℚ) (w : Above E v) :
    Continuous (fun u => projection v w (localRow j B v u)) := by
  simp only [localRow, MonoidHom.coe_mk, OneHom.coe_mk, map_prod, apply_ite (projection v w), map_one]
  apply continuous_finsetProd
  intro τ _
  by_cases h : τ ∈ B
  · simp only [h, ite_true]
    exact continuous_component_projection v w (j τ)
  · simp only [h, ite_false]
    exact continuous_const

lemma isClosed_localRow_eq (j : Emb K → K →ₐ[ℚ] E) (B : Row K) (a : E) :
    IsClosed {u | ∀ v, localRow j B v u = (1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] a} := by
  have he (v : Place ℚ) (x y : Local v E) :
      x = y ↔ ∀ w : Above E v, projection v w x = projection v w y := by
    exact ⟨by rintro rfl w; rfl, fun h =>
      (finitePlaceTensorRingEquivAboveAdic (K := ℚ) (L := E) v).injective (funext h)⟩
  simp only [he, Set.ofPred_forall]
  exact isClosed_iInter fun v => isClosed_iInter fun w =>
    isClosed_eq (continuous_localRow_projection j B v w) continuous_const

end DiagonalKernel
end TorsionFields.Geometry
