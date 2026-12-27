import Research.Geometry.TangentMatrixCoordinates

/-! Extension of an arbitrary tangent frame along a chosen coefficient
embedding. No ambient scalar tower on the two fields is required. -/
noncomputable section
namespace TorsionFields.Geometry.Model
open Module TensorProduct

variable {K D E : Type} [Field K] [NumberField K] [Field D] [Algebra K D]
  [Field E] [Algebra K E] (Y : Model K) (P : Y.Pt D) (i : D →ₐ[K] E)
  {J : Type} (B : Basis J D (Y.TangentSpace P))

/-- The basis obtained by scalar extension of the geometric tangent vectors. -/
def tangentBasisChange : Basis J E (Y.TangentSpace (Y.change i P)) := by
  letI : Algebra D E := i.toRingHom.toAlgebra
  haveI : IsScalarTower K D E := IsScalarTower.of_algebraMap_eq fun x => (i.commutes x).symm
  exact (Algebra.TensorProduct.basis E B).map (Y.tangentBaseChange P E)

theorem tangentVector_tangentBasisChange (j : J) :
    Y.tangentVector (Y.change i P) (Y.tangentBasisChange P i B j) = (Y.tangentVector P (B j)).extend i := by
  let : Algebra D E := i.toRingHom.toAlgebra
  have : IsScalarTower K D E := IsScalarTower.of_algebraMap_eq fun x => (i.commutes x).symm
  change Y.tangentVector (Y.change (IsScalarTower.toAlgHom K D E) P)
    (((Algebra.TensorProduct.basis E B).map (Y.tangentBaseChange P E)) j) = _
  rw [Basis.map_apply, Algebra.TensorProduct.basis_apply]
  exact Y.tangentBaseChange_one P E (B j)

theorem finrank_tangentSpace_change :
    finrank E (Y.TangentSpace (Y.change i P)) = finrank D (Y.TangentSpace P) := by
  let : Algebra D E := i.toRingHom.toAlgebra
  have : IsScalarTower K D E := IsScalarTower.of_algebraMap_eq fun x => (i.commutes x).symm
  exact (Y.tangentBaseChange P E).finrank_eq.symm.trans Module.finrank_baseChange

/-- Scalar extension in the transported basis is entrywise on the actual
return matrices, with the original ideals regarded as returns upstairs. -/
theorem tangentMatrix_change [Fintype J] [DecidableEq J] (a : Y.returnSubmonoid P) :
    Y.tangentMatrix (Y.change i P) (Y.tangentBasisChange P i B) (Y.changeReturn P i a) =
      (Y.tangentMatrix P B a).map i.toRingHom := by
  let : Algebra D E := i.toRingHom.toAlgebra
  have : IsScalarTower K D E := IsScalarTower.of_algebraMap_eq fun x => (i.commutes x).symm
  let j := IsScalarTower.toAlgHom K D E
  let C := Algebra.TensorProduct.basis E B
  let T := Y.tangentBaseChange P E
  change LinearMap.toMatrix (C.map T) (C.map T) (Y.tangentAction (Y.change j P) (Y.changeReturn P j a)) =
    (LinearMap.toMatrix B B (Y.tangentAction P a)).map (algebraMap D E)
  rw [← LinearMap.toMatrix_baseChange]
  ext k l
  rw [LinearMap.toMatrix_apply, Basis.map_apply, ← Y.tangentBaseChange_action,
    Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, LinearMap.toMatrix_apply]

#print axioms tangentBasisChange
#print axioms tangentVector_tangentBasisChange
#print axioms finrank_tangentSpace_change
#print axioms tangentMatrix_change
end TorsionFields.Geometry.Model
