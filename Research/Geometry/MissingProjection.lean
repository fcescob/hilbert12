import Research.Geometry.SplitComponents
import Research.Geometry.DiagonalKernelLocal

noncomputable section
namespace TorsionFields.Geometry.Missing
open DiagonalKernel
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {v : Place ℚ}

/-- In the ordinary completion coordinates of a rational block, evaluation at
any embedding into the base completion is a finite-dimensional linear map. -/
theorem continuous_eval_component (j : K →ₐ[ℚ] v.adicCompletion ℚ) :
    Continuous ((SplitComponents.evalUnit j).comp (component K v)) := by
  let A := v.adicCompletion ℚ
  let : NontriviallyNormedField A := NontriviallyNormedField.ofNormNeOne (by
    obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (v.adicCompletionIntegers ℚ)
    exact ⟨(π : v.adicCompletion ℚ), fun h => hπ.ne_zero (Subtype.ext h),
      ne_of_lt (RayClass.local_irreducible_norm_lt_one v hπ)⟩)
  let : ∀ w : Above K v, Algebra A (w.val.adicCompletion K) :=
    fun w => (finitePlaceAdicCompletionMap ℚ K v w).toAlgebra
  let : ∀ w : Above K v, ContinuousSMul A (w.val.adicCompletion K) :=
    fun w => continuousSMul_of_algebraMap _ _ (finitePlaceAdicCompletionMap_continuous ℚ K v w)
  let V := ∀ w : Above K v, w.val.adicCompletion K
  let e : Local v K ≃ₐ[A] V := AlgEquiv.ofRingEquiv
    (f := finitePlaceTensorRingEquivAboveAdic (K := ℚ) (L := K) v) (by
      intro x
      funext w
      rw [Algebra.TensorProduct.algebraMap_apply, finitePlaceTensorRingEquivAboveAdic_tmul,
        map_one, mul_one]
      rfl)
  let : FiniteDimensional A V := FiniteDimensional.of_surjective e.toLinearMap e.surjective
  have he : Continuous (fun u : IdeleGroup K => e (component K v u).val) := by
    apply continuous_pi
    intro w
    have hw : Continuous (fun x : FiniteIdeleGroup K => x w.val) := RestrictedProduct.continuous_eval _
    exact ((Units.continuous_val.comp hw).comp continuous_snd).congr fun u =>
      (component_block v u w).symm
  let p := Algebra.TensorProduct.liftEquivRight ℚ A K A j
  rw [Units.isEmbedding_val₀.continuous_iff]
  apply ((p.toLinearMap.comp e.symm.toLinearMap).continuous_of_finiteDimensional.comp he).congr
  intro u
  exact congrArg p (e.symm_apply_apply (component K v u).val)

#print axioms continuous_eval_component
end TorsionFields.Geometry.Missing
