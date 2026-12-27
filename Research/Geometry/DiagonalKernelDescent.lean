import Research.Geometry.DiagonalKernelLocal

noncomputable section
namespace TorsionFields.Geometry
open TorsionFields.Rigidity.CM
open scoped Classical TensorProduct NumberField

variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]

theorem diag_injective (v : Place ℚ) : Function.Injective (diag v) := by
  intro a b h
  apply Units.ext
  exact Algebra.TensorProduct.includeRight_injective
    (R := ℚ) (A := v.adicCompletion ℚ) (B := ℂ)
    (algebraMap ℚ (v.adicCompletion ℚ)).injective (congrArg Units.val h)

namespace DiagonalKernel

private lemma localRow_eq (i : Emb E) (j : Emb K → K →ₐ[ℚ] E) (hj : ∀ τ, i.comp (j τ) = τ)
    (B : Row K) (u : IdeleGroup K) (v : Place ℚ) :
    Algebra.TensorProduct.map (AlgHom.id ℚ (v.adicCompletion ℚ)) i (localRow j B v u) =
      (weightNorm (indicator B) v u).val := by
  simp only [localRow, weightNorm, MonoidHom.coe_mk, OneHom.coe_mk, character, map_prod,
    Units.coe_prod]
  refine Finset.prod_congr rfl fun τ _ => ?_
  by_cases h : τ ∈ B
  · simp only [indicator,h,ite_true,zpow_one]
    let f := AlgHom.id ℚ (v.adicCompletion ℚ)
    have he := Algebra.TensorProduct.map_comp f f i (j τ)
    rw [hj] at he
    exact DFunLike.congr_fun he.symm (component K v u).val
  · simp [indicator,h]

lemma localRow_to_weightNorm (i : Emb E) (j : Emb K → K →ₐ[ℚ] E) (hj : ∀ τ, i.comp (j τ) = τ)
    {B : Row K} {u : IdeleGroup K} {a : Eˣ}
    (ha : ∀ v, localRow j B v u = (1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] a.val) (v : Place ℚ) :
    weightNorm (indicator B) v u = diag v (Units.map i.toMonoidHom a) := by
  apply Units.ext
  rw [← localRow_eq i j hj, ha]
  exact Algebra.TensorProduct.map_tmul (AlgHom.id ℚ (v.adicCompletion ℚ)) i 1 a.val

/-- A common complex witness already lies in the chosen splitting field. We retract
only the second tensor factor, using the same rational linear retraction at every prime. -/
lemma exists_localRow_eq (i : Emb E) (j : Emb K → K →ₐ[ℚ] E) (hj : ∀ τ, i.comp (j τ) = τ)
    {B : Row K} {u : IdeleGroup K} {b : ℂˣ} (hb : ∀ v, weightNorm (indicator B) v u = diag v b) :
    ∃ a : Eˣ, Units.map i.toMonoidHom a = b ∧
      ∀ v, localRow j B v u = (1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] a.val := by
  obtain ⟨f,hf⟩ := i.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr i.injective)
  have he (v : Place ℚ) : localRow j B v u = (1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] f b.val := by
    have h := (localRow_eq i j hj B u v).trans (congrArg Units.val (hb v))
    let idv := LinearMap.id (R := ℚ) (M := v.adicCompletion ℚ)
    change TensorProduct.map idv i.toLinearMap (localRow j B v u) =
      (1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] b.val at h
    have ht := congrArg (TensorProduct.map idv f) h
    rw [TensorProduct.map_map, hf, TensorProduct.map_tmul] at ht
    simpa only [idv,LinearMap.comp_id,TensorProduct.map_id,LinearMap.id_apply] using ht
  let v := RayClass.rationalPrime ⟨2,Nat.prime_two⟩
  have hval : i (f b.val) = b.val := by
    have h := (localRow_eq i j hj B u v).trans (congrArg Units.val (hb v))
    rw [he, Algebra.TensorProduct.map_tmul] at h
    exact Algebra.TensorProduct.includeRight_injective
      (R := ℚ) (A := v.adicCompletion ℚ) (B := ℂ)
      (algebraMap ℚ (v.adicCompletion ℚ)).injective h
  have hn : f b.val ≠ 0 := fun h => b.ne_zero (hval.symm.trans (by rw [h,map_zero]))
  exact ⟨Units.mk0 _ hn,Units.ext hval,he⟩

private lemma integral_projection_norm_le_one (j : Emb K → K →ₐ[ℚ] E) (B : Row K)
    (v : Place ℚ) (w : Above E v) {u : IdeleGroup K} (hu : u ∈ IdeleGroup.integralAtFinitePlaces) :
    ‖projection v w (localRow j B v u)‖ ≤ 1 := by
  let g : FiniteIdeleGroup K → ℝ := fun x => ‖projection v w (localRow j B v (1, x))‖
  have hg : Continuous g := ((continuous_localRow_projection j B v w).comp
    (continuous_const.prodMk continuous_id)).norm
  obtain ⟨c,hc⟩ := (FiniteIdeleGroup.isCompact_integralSubgroup (K := K)).bddAbove_image hg.continuousOn
  by_contra! h
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt c h
  have ht := hc (Set.mem_image_of_mem g (FiniteIdeleGroup.integralSubgroup.pow_mem
    (show u.2 ∈ FiniteIdeleGroup.integralSubgroup from hu) n))
  have he : localRow j B v (1, u.2 ^ n) = localRow j B v (u ^ n) := by
    have hf : component K v (1, u.2 ^ n) = component K v (u ^ n) :=
      component_eq_of_finite_eq v (by rfl)
    simp only [localRow, MonoidHom.coe_mk, OneHom.coe_mk, hf]
  apply hn.not_ge
  simpa only [g,he,map_pow,norm_pow] using ht

/-- Boundedness on compact finite unit ideles also bounds all powers and inverse
powers. Thus the descended scalar and its inverse are integral at every place. -/
lemma localRow_integral_unit (j : Emb K → K →ₐ[ℚ] E) (B : Row K)
    {u : IdeleGroup K} (hu : u ∈ IdeleGroup.integralAtFinitePlaces) {a : Eˣ}
    (ha : ∀ v, localRow j B v u = (1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] a.val) :
    a ∈ (RayClass.integralUnitToFieldUnit (K := E)).range := by
  rw [← RayClass.toPrincipalIdeal_eq_one_iff_mem_integralUnits,
    ← IdeleGroup.fractionalIdeal_principalIdele, ← MonoidHom.mem_ker, IdeleGroup.fractionalIdeal_ker]
  apply (FiniteIdeleGroup.mem_integralSubgroup_iff _).mpr
  intro w
  let v := finitePlaceBelow (K := ℚ) w
  let t : Above E v := ⟨w,rfl⟩
  let x := (IdeleGroup.principalIdele E a).2 w
  have hx : projection v t (localRow j B v u) = x.val := by
    rw [ha,projection_tmul_one]
    rfl
  have hy : projection v t (localRow j B v u⁻¹) = x⁻¹.val := by
    rw [Units.val_inv_eq_inv_val,← hx]
    exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one])
  constructor
  · apply mem_adicCompletionIntegers_of_norm_le_one
    change ‖x.val‖ ≤ 1
    rw [← hx]
    exact integral_projection_norm_le_one j B v t hu
  · apply mem_adicCompletionIntegers_of_norm_le_one
    change ‖x⁻¹.val‖ ≤ 1
    rw [← hy]
    exact integral_projection_norm_le_one j B v t (IdeleGroup.integralAtFinitePlaces.inv_mem hu)

end DiagonalKernel
end TorsionFields.Geometry
