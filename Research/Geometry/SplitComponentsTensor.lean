import Research.Geometry.Statement

noncomputable section
namespace TorsionFields.Geometry
open scoped Classical TensorProduct

namespace SplitComponents
variable {A K L M : Type} [Field A] [Algebra ℚ A] [Field K] [Algebra ℚ K]
    [Field L] [Algebra ℚ L] [Field M] [Algebra ℚ M]

/-- Evaluation of the right tensor factor at a chosen local embedding. -/
def evalUnit (f : K →ₐ[ℚ] A) : (A ⊗[ℚ] K)ˣ →* Aˣ :=
  Units.map ((Algebra.TensorProduct.liftEquivRight ℚ A K A) f).toMonoidHom

def pushUnit (A : Type) [Field A] [Algebra ℚ A] (f : K →ₐ[ℚ] L) :
    (A ⊗[ℚ] K)ˣ →* (A ⊗[ℚ] L)ˣ :=
  Units.map (Algebra.TensorProduct.map (AlgHom.id ℚ A) f).toMonoidHom

theorem pushUnit_injective (f : K →ₐ[ℚ] L) : Function.Injective (pushUnit A f) :=
  Units.map_injective (Module.Flat.lTensor_preserves_injective_linearMap
    (M := A) f.toLinearMap f.injective)

theorem pushUnit_comp (g : L →ₐ[ℚ] M) (f : K →ₐ[ℚ] L) (x : (A ⊗[ℚ] K)ˣ) :
    pushUnit A g (pushUnit A f x) = pushUnit A (g.comp f) x := by
  apply Units.ext
  exact DFunLike.congr_fun
    (Algebra.TensorProduct.map_comp (AlgHom.id ℚ A) (AlgHom.id ℚ A) g f).symm x.val

theorem evalUnit_pushUnit (g : L →ₐ[ℚ] A) (f : K →ₐ[ℚ] L) (x : (A ⊗[ℚ] K)ˣ) :
    evalUnit g (pushUnit A f x) = evalUnit (g.comp f) x := by
  apply Units.ext
  change (Algebra.TensorProduct.liftEquivRight ℚ A L A g)
    (Algebra.TensorProduct.map (AlgHom.id ℚ A) f x.val) =
    (Algebra.TensorProduct.liftEquivRight ℚ A K A (g.comp f)) x.val
  induction x.val using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a k =>
    rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.liftEquivRight_apply,
      Algebra.TensorProduct.liftEquivRight_apply, Algebra.TensorProduct.lift_tmul,
      Algebra.TensorProduct.lift_tmul]
    rfl

variable [FiniteDimensional ℚ K] {ι : Type} [Fintype ι]

/-- Distinct local embeddings form a basis of the dual after scalar extension. -/
private theorem eval_bijective (f : ι → K →ₐ[ℚ] A) (hf : Function.Injective f)
    (hc : Fintype.card ι = Module.finrank ℚ K) :
    Function.Bijective (AlgHom.pi (fun i =>
      Algebra.TensorProduct.liftEquivRight ℚ A K A (f i))) := by
  let e := Algebra.TensorProduct.liftEquivRight ℚ A K A
  let F : A ⊗[ℚ] K →ₐ[A] (ι → A) := AlgHom.pi fun i => e (f i)
  have hd : Module.finrank A (A ⊗[ℚ] K) = Module.finrank A (ι → A) := by
    rw [Module.finrank_baseChange, Module.finrank_pi, hc]
  have hi := (linearIndependent_algHom_toLinearMap A (A ⊗[ℚ] K) A).comp
    (e ∘ f) (e.injective.comp hf)
  have hcard : Fintype.card ι = Module.finrank A (A ⊗[ℚ] K →ₗ[A] A) := by
    rw [Module.finrank_linearMap, Module.finrank_self, mul_one, hd, Module.finrank_pi]
  let : Nonempty ι := Fintype.card_pos_iff.mp (hc.symm ▸ Module.finrank_pos)
  have hinj : Function.Injective F.toLinearMap := by
    intro x y heq
    apply (Module.evalEquiv A (A ⊗[ℚ] K)).injective
    apply (basisOfLinearIndependentOfCardEqFinrank hi hcard).ext
    intro i
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
    exact congrFun heq i
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hinj⟩

/-- Evaluation at a full tuple of embeddings also splits the unit group. -/
theorem evalUnit_bijective (f : ι → K →ₐ[ℚ] A) (hf : Function.Injective f)
    (hc : Fintype.card ι = Module.finrank ℚ K) :
    Function.Bijective (fun x : (A ⊗[ℚ] K)ˣ => fun i => evalUnit (f i) x) := by
  let e := AlgEquiv.ofBijective _ (eval_bijective f hf hc)
  exact ((Units.mapEquiv e.toMulEquiv).trans MulEquiv.piUnits).bijective

end SplitComponents
end TorsionFields.Geometry
