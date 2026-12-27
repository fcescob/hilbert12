import Research.Geometry.KernelProjectorMaps
import Research.Geometry.SplitComponentsTensor
import Research.Geometry.IdealIdeles
import Research.Geometry.LocalProducts

/-! Project a moving approximation by a single integral matrix. The resulting
principal elements lie in the exact kernel and approximate a fixed positive
power at every finite place. No approximation property of a torus is assumed. -/
noncomputable section
namespace TorsionFields.Geometry
open Filter Topology DiagonalKernel SplitComponents TorsionFields.Rigidity.CM
open scoped Classical TensorProduct NumberField

variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
  {S : Set (Row K)} {u : IdeleGroup K}

namespace KernelProjector

/-- Continuity of a whole local block may be checked after passage to a
splitting field. The retraction used here is linear, not multiplicative. -/
private lemma continuous_of_push (v : Place ℚ) (j : K →ₐ[ℚ] E)
    (x : IdeleGroup K → (Local v K)ˣ)
    (h : ∀ w : Above E v, Continuous (fun t => projection v w
      (pushUnit (v.adicCompletion ℚ) j (x t)).val)) (w : Above K v) :
    Continuous (fun t => projection v w (x t).val) := by
  let A := v.adicCompletion ℚ
  let : NontriviallyNormedField A := NontriviallyNormedField.ofNormNeOne (by
    obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible (v.adicCompletionIntegers ℚ)
    exact ⟨(π : v.adicCompletion ℚ),fun h => hπ.ne_zero (Subtype.ext h),
      ne_of_lt (RayClass.local_irreducible_norm_lt_one v hπ)⟩)
  let : ∀ t : Above E v, Algebra A (t.val.adicCompletion E) :=
    fun t => (finitePlaceAdicCompletionMap ℚ E v t).toAlgebra
  let : ∀ t : Above E v, ContinuousSMul A (t.val.adicCompletion E) :=
    fun t => continuousSMul_of_algebraMap _ _ (finitePlaceAdicCompletionMap_continuous ℚ E v t)
  let : Algebra A (w.val.adicCompletion K) := (finitePlaceAdicCompletionMap ℚ K v w).toAlgebra
  let : ContinuousSMul A (w.val.adicCompletion K) :=
    continuousSMul_of_algebraMap _ _ (finitePlaceAdicCompletionMap_continuous ℚ K v w)
  let V := ∀ t : Above E v, t.val.adicCompletion E
  let e : Local v E ≃ₐ[A] V := AlgEquiv.ofRingEquiv
    (f := finitePlaceTensorRingEquivAboveAdic (K := ℚ) (L := E) v) (by
      intro y
      funext t
      rw [Algebra.TensorProduct.algebraMap_apply,finitePlaceTensorRingEquivAboveAdic_tmul,
        map_one,mul_one]
      rfl)
  let : FiniteDimensional A V := FiniteDimensional.of_surjective e.toLinearMap e.surjective
  let p : Local v K →ₐ[A] w.val.adicCompletion K :=
    { projection v w with
      commutes' := fun y => by
        change projection v w (y ⊗ₜ[ℚ] (1 : K)) = _
        rw [projection_tmul,map_one,mul_one]
        rfl }
  let f : Local v K →ₐ[A] Local v E := Algebra.TensorProduct.map (AlgHom.id A A) j
  have hi : Function.Injective f.toLinearMap :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := A) j.toLinearMap j.injective
  obtain ⟨g,hg⟩ := f.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  have he : Continuous (fun t => e (f (x t).val)) := continuous_pi h
  apply (((p.toLinearMap.comp g).comp e.symm.toLinearMap).continuous_of_finiteDimensional.comp he).congr
  intro t
  change p (g (e.symm (e (f (x t).val)))) = _
  rw [e.symm_apply_apply]
  exact congrArg p (DFunLike.congr_fun hg (x t).val)

private lemma continuous_pushUnit (v : Place ℚ) (j : K →ₐ[ℚ] E) (w : Above E v) :
    Continuous (fun t : IdeleGroup K => Units.map (projection v w).toMonoidHom
      (pushUnit (v.adicCompletion ℚ) j (component K v t))) := by
  rw [Units.isEmbedding_val₀.continuous_iff]
  let i : Emb K := IsAlgClosed.lift
  have h := continuous_localRow_projection (fun _ => j) {i} v w
  simp only [localRow,MonoidHom.coe_mk,OneHom.coe_mk,Set.mem_singleton_iff,
    Finset.prod_ite_eq',Finset.mem_univ,ite_true] at h
  exact h

variable (P : KernelProjector S)

/-- An integral weight, not assumed nonnegative, acts continuously on idèles. -/
theorem continuous_projection (v : Place ℚ) (w : Above K v) :
    Continuous (fun t => Units.map (projection v w).toMonoidHom
      (P.localMap v (component K v t))) := by
  let D := IntermediateField.normalClosure ℚ K ℂ
  let : NumberField D := NumberField.of_module_finite ℚ D
  let j := (normalClosure.algHomEquiv ℚ K ℂ).symm
  have hj (τ : Emb K) : D.val.comp (j τ) = τ := j.symm_apply_apply τ
  let i : Emb K := IsAlgClosed.lift
  let x (t : IdeleGroup K) := P.localMap v (component K v t)
  have he (t : IdeleGroup K) : pushUnit (v.adicCompletion ℚ) (j i) (x t) =
      P.H (fun τ => pushUnit (v.adicCompletion ℚ) (j τ) (component K v t)) i := by
    apply pushUnit_injective D.val
    simp only [H_map, pushUnit_comp, hj]
    exact P.localMap_apply v _ i
  rw [Units.isEmbedding_val₀.continuous_iff]
  refine continuous_of_push v (j i) x (fun y => ?_) w
  have hc : Continuous (fun t => Units.map (projection v y).toMonoidHom
      (pushUnit (v.adicCompletion ℚ) (j i) (x t))) := by
    simp only [he,H_map]
    simp only [H_apply,character]
    apply continuous_finsetProd
    exact fun τ _ => (continuous_pushUnit v (j τ) y).zpow _
  exact Units.continuous_val.comp hc

private lemma principal_block (v : Place ℚ) (a : Kˣ) :
    component K v (IdeleGroup.principalIdele K a) = localFieldIdeleInclusion (K := ℚ) v a := by
  rw [← relativeIdeleBaseChangeMulEquiv_principalIdele (K := ℚ),component,
    MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MulEquiv.symm_apply_apply,
    RelativeIdeleGroup.finiteComponent_principalIdele]

/-- Simultaneous convergence for the projected principal ratios. -/
theorem tendsto_globalMap (M : MovingIdeals u) (hu : u ∈ localKernel S) (w : Place K) :
    Tendsto (fun n => (IdeleGroup.principalIdele K (P.globalMap (M.α n))).2 w) atTop
      (𝓝 ((u⁻¹ ^ P.c).2 w)) := by
  let v := finitePlaceBelow (K := ℚ) w
  let t : Level K → IdeleGroup K := fun n => (u⁻¹.1,
    ((idealIdele K (M.a n) / u / IdeleGroup.principalIdele K (M.α n)).2)⁻¹ / u.2)
  have ht : Tendsto t atTop (𝓝 u⁻¹) := by
    have h := M.tendsto_error.inv.div_const u.2
    rw [inv_one,one_div] at h
    exact tendsto_const_nhds.prodMk_nhds h
  let r : Above K v := ⟨w,rfl⟩
  have hp := ((P.continuous_projection v r).tendsto _).comp ht
  have hc : P.localMap v (component K v u⁻¹) = component K v (u⁻¹ ^ P.c) :=
    P.localMap_component v _ (fun B hB => (mem_localKernel.mp ((localKernel S).inv_mem hu)).2 B hB v)
  simp only [Function.comp_def,hc] at hp
  have hproj (b : IdeleGroup K) : Units.map (projection v r).toMonoidHom (component K v b) = b.2 w :=
    Units.ext (component_block v b r)
  rw [hproj] at hp
  apply hp.congr'
  filter_upwards [M.eventually_component v] with n hn
  have he : component K v (t n) = component K v (IdeleGroup.principalIdele K (M.α n)) := by
    rw [component_eq_of_finite_eq v (u := t n)
      (t := (idealIdele K (M.a n) / u / IdeleGroup.principalIdele K (M.α n))⁻¹ / u) rfl,
      map_div,map_inv,map_div,map_div,hn,one_div,inv_div,div_inv_eq_mul,mul_div_cancel_right]
  rw [he,principal_block,P.localMap_global,← principal_block,hproj]

end KernelProjector
#print axioms KernelProjector.continuous_projection
#print axioms KernelProjector.tendsto_globalMap
end TorsionFields.Geometry
