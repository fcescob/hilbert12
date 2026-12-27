import Research.Geometry.TangentMatrixChange
import Research.Geometry.SemisimpleFamilyCharacters

/-! Link the entrywise matrix extension in `SemisimpleFamily` to the
geometric tangent space of the changed point. -/
noncomputable section
namespace TorsionFields.Geometry.Model
open Module TensorProduct SemisimpleFamily
open scoped Classical Matrix

variable {K D : Type} [Field K] [NumberField K] [Field D] [Algebra K D]
  (Y : Model K) (P : Y.Pt D) {n : Type} [Fintype n] [DecidableEq n]
  (B : Basis n D (Y.TangentSpace P))

/-- The return representation in any chosen basis. -/
def tangentMatrix : Y.returnSubmonoid P →* Matrix n n D :=
  (LinearMap.toMatrixAlgEquiv B).toAlgHom.toMonoidHom.comp (Y.tangentAction P)

lemma tangentMatrix_apply (a : Y.returnSubmonoid P) :
    Y.tangentMatrix P B a = LinearMap.toMatrix B B (Y.tangentAction P a) := rfl

lemma tangentMatrix_isUnit {a : Y.returnSubmonoid P} (h : IsUnit (Y.tangentAction P a)) :
    IsUnit (Y.tangentMatrix P B a) := h.map (LinearMap.toMatrixAlgEquiv B)

lemma tangentMatrix_semisimple {a : Y.returnSubmonoid P} (h : (Y.tangentAction P a).IsSemisimple) :
    Module.End.IsSemisimple (Matrix.toLin' (Y.tangentMatrix P B a)) := by
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero h.minpoly_squarefree
  rw [← minpoly.dvd_iff, Matrix.minpoly_toLin', tangentMatrix_apply, LinearMap.minpoly_toMatrix]

section Change
variable (E : Type) [Field E] [Algebra D E] [Algebra K E] [IsScalarTower K D E]
local notation "ι" => IsScalarTower.toAlgHom K D E
local notation "Q" => Y.change ι P

/-- Column vectors in the extended basis represent actual tangent vectors. -/
def tangentCoordinates : (n → E) ≃ₗ[E] Y.TangentSpace Q :=
  (Algebra.TensorProduct.basis E B).equivFun.symm.trans (Y.tangentBaseChange P E)

theorem tangentCoordinates_action (a : Y.returnSubmonoid P) (v : n → E) :
    Y.tangentCoordinates P B E (extend E (Y.tangentMatrix P B a) v) =
      Y.tangentAction Q (Y.changeReturn P ι a) (Y.tangentCoordinates P B E v) := by
  let C := Algebra.TensorProduct.basis E B
  have h (w : E ⊗[D] Y.TangentSpace P) :
      extend E (Y.tangentMatrix P B a) (C.equivFun w) =
        C.equivFun ((Y.tangentAction P a).baseChange E w) := by
    rw [extend_apply, tangentMatrix_apply, ← LinearMap.toMatrix_baseChange]
    exact LinearMap.toMatrix_mulVec_repr C C _ _
  obtain ⟨w, rfl⟩ := C.equivFun.surjective v
  rw [h]
  change Y.tangentBaseChange P E (C.equivFun.symm (C.equivFun _)) =
    Y.tangentAction Q _ (Y.tangentBaseChange P E (C.equivFun.symm (C.equivFun w)))
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, tangentBaseChange_action]

theorem vector_of_matrix_eigen (χ : Y.returnSubmonoid P →* Eˣ) {v : n → E} (hv : v ≠ 0)
    (he : ∀ a, extend E (Y.tangentMatrix P B a) v = (χ a).val • v) :
    (Y.tangentVector Q (Y.tangentCoordinates P B E v)).Nonzero ∧
      (Y.tangentVector Q (Y.tangentCoordinates P B E v)).Eigen (IdealCharacter.ofSubmonoid χ) := by
  refine Y.vector_of_eigen Q (Y.returnSubmonoid_change P ι).ge
    ((Y.tangentCoordinates P B E).map_ne_zero_iff.mpr hv) ?_
  intro a ha
  rw [IdealCharacter.ofSubmonoid_apply χ a ha]
  exact (Y.tangentCoordinates_action P B E ⟨a, ha⟩ v).symm.trans
    ((congrArg (Y.tangentCoordinates P B E) (he ⟨a, ha⟩)).trans (map_smul _ _ _))

end Change

/-- A simultaneous matrix eigenbasis over a finite extension gives a basis
of the changed tangent space, with the very same geometric eigencharacters. -/
theorem exists_tangent_eigenbasis [NumberField D]
    (hu : ∀ a, IsUnit (Y.tangentAction P a))
    (hs : ∀ a, (Y.tangentAction P a).IsSemisimple) :
    ∃ E : IntermediateField D (AlgebraicClosure D), FiniteDimensional D E ∧ NumberField E ∧
      ∃ (C : Basis (Fin (finrank D (Y.TangentSpace P))) E
          (Y.TangentSpace (Y.change (IsScalarTower.toAlgHom K D E) P)))
        (χ : Fin (finrank D (Y.TangentSpace P)) → Y.returnSubmonoid P →* Eˣ),
        ∀ j, (Y.tangentVector _ (C j)).Nonzero ∧
          (Y.tangentVector _ (C j)).Eigen (IdealCharacter.ofSubmonoid (χ j)) := by
  let B₀ := Module.finBasis D (Y.TangentSpace P)
  obtain ⟨E, hE, F, χ, he⟩ := finite_eigencharacters (Y.tangentMatrix P B₀)
    (fun a => Y.tangentMatrix_isUnit P B₀ (hu a)) (fun a => Y.tangentMatrix_semisimple P B₀ (hs a))
  refine ⟨E, hE, NumberField.of_module_finite D E, F.map (Y.tangentCoordinates P B₀ E), χ, ?_⟩
  intro j
  exact Y.vector_of_matrix_eigen P B₀ E (χ j) (F.ne_zero j) (he j)

#print axioms tangentMatrix
#print axioms tangentCoordinates_action
#print axioms vector_of_matrix_eigen
#print axioms exists_tangent_eigenbasis
end TorsionFields.Geometry.Model
