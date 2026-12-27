import Research.Geometry.TangentMatrixChange

/-! Rational finiteness of a family of matrices obtained by restricting a
scalar extension. An invariant subspace need not itself descend to the
number field, and its dimension need not be the ambient dimension. -/
noncomputable section
namespace TorsionFields.Geometry
open TensorProduct
open scoped Classical Matrix

variable {D F I J : Type} [Field D] [NumberField D] [Field F] [CharZero F] [Algebra D F]
  [Fintype J] [DecidableEq J]

/-- A fixed linear left inverse expresses each restricted matrix as the
image of an operator in a finite-dimensional rational vector space. -/
theorem finite_span_of_injective_intertwiner {V : Type} [AddCommGroup V] [Module D V]
    [Module.Finite D V] (M : I → Matrix J J F) (T : I → Module.End D V)
    (u : (J → F) →ₗ[F] F ⊗[D] V) (hu : Function.Injective u)
    (he : ∀ a x, u (M a *ᵥ x) = (T a).baseChange F (u x)) :
    Module.Finite ℚ (Submodule.span ℚ (Set.range M)) := by
  obtain ⟨r, hr⟩ := u.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hu)
  let L : Module.End F (F ⊗[D] V) →ₗ[F] Matrix J J F :=
    LinearMap.toMatrix'.toLinearMap.comp ((r.compRight F).comp (u.lcomp F _))
  let := Module.restrictScalars ℚ D (Module.End D V)
  have : Module.Finite ℚ (Module.End D V) := Module.Finite.trans D _
  let f : Module.End D V →ₗ[ℚ] Matrix J J F :=
    ((L.restrictScalars D).comp (LinearMap.baseChangeHom D F V V)).restrictScalars ℚ
  have h : Submodule.span ℚ (Set.range M) ≤ LinearMap.range f := by
    rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    refine ⟨T a, ?_⟩
    apply Matrix.mulVec_injective
    funext x
    change LinearMap.toMatrix' (r.comp (((T a).baseChange F).comp u)) *ᵥ x = _
    rw [LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, LinearMap.comp_apply, ← he]
    exact LinearMap.congr_fun hr _
  exact Module.Finite.of_injective (Submodule.inclusion h) (Submodule.inclusion_injective h)

namespace Model
variable {K : Type} [Field K] [NumberField K] [Algebra K D] [Algebra K F] [IsScalarTower K D F]
  (Y : Model K) (Z : Y.Pt D)
local notation "ι" => IsScalarTower.toAlgHom K D F
local notation "Q" => Y.change ι Z

/-- Any subrepresentation of the changed tangent action has finite rational
span, including when its return ideals are presented by an auxiliary set. -/
theorem finite_span_of_tangent_intertwiner (M : I → Matrix J J F)
    (a : I → Y.returnSubmonoid Q) (u : (J → F) →ₗ[F] Y.TangentSpace Q)
    (hu : Function.Injective u) (he : ∀ i x, u (M i *ᵥ x) = Y.tangentAction Q (a i) (u x)) :
    Module.Finite ℚ (Submodule.span ℚ (Set.range M)) := by
  let b (i : I) := Submonoid.inclusion (Y.returnSubmonoid_change Z ι).le (a i)
  let e := Y.tangentBaseChange Z F
  refine finite_span_of_injective_intertwiner M (fun i => Y.tangentAction Z (b i))
    (e.symm.toLinearMap.comp u) (e.symm.injective.comp hu) ?_
  intro i x
  change e.symm (u (M i *ᵥ x)) = (Y.tangentAction Z (b i)).baseChange F (e.symm (u x))
  rw [e.symm_apply_eq, he]
  have h := Y.tangentBaseChange_action Z F (b i) (e.symm (u x))
  rw [show Y.tangentBaseChange Z F (e.symm (u x)) = u x from e.apply_symm_apply _] at h
  exact h.symm

end Model

#print axioms finite_span_of_injective_intertwiner
#print axioms Model.finite_span_of_tangent_intertwiner
end TorsionFields.Geometry
