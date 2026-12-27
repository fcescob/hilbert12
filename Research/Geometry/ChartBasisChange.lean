import Research.Geometry.SplitChart
import Mathlib.RingTheory.MvPowerSeries.Rename

/-! Integral changes of coordinates on split charts, simultaneously for all return maps. -/
noncomputable section
namespace TorsionFields.Geometry.Model.SplitChart
open AlgebraicGeometry CategoryTheory NumberField IsLocalRing Disk Rigidity.Chart MvPowerSeries

section Linear
variable {J R : Type*} [CommRing R] [Fintype J] [DecidableEq J]

private def linearEquiv (U : (Matrix J J R)ˣ) :
    MvPowerSeries J R ≃ₐ[R] MvPowerSeries J R :=
  AlgEquiv.ofAlgHom (substAlgHom (hasSubst_linearSubst (U : Matrix J J R)))
    (substAlgHom (hasSubst_linearSubst (↑U⁻¹ : Matrix J J R)))
    (AlgHom.ext fun x ↦ by
      simp only [AlgHom.comp_apply, substAlgHom_apply, subst_comp_subst_apply
        (hasSubst_linearSubst _) (hasSubst_linearSubst _), linearSubst_mul,
        Units.inv_mul, linearSubst_one, subst_self, id_eq, AlgHom.id_apply])
    (AlgHom.ext fun x ↦ by
      simp only [AlgHom.comp_apply, substAlgHom_apply, subst_comp_subst_apply
        (hasSubst_linearSubst _) (hasSubst_linearSubst _), linearSubst_mul,
        Units.mul_inv, linearSubst_one, subst_self, id_eq, AlgHom.id_apply])

private theorem linearEquiv_symm_X (U : (Matrix J J R)ˣ) (i : J) :
    (linearEquiv U).symm (MvPowerSeries.X i) = linearSubst (↑U⁻¹ : Matrix J J R) i :=
  substAlgHom_X (hasSubst_linearSubst _) i
end Linear

variable {K D : Type} [Field K] [NumberField K] [Field D] [Algebra K D]
  {p : ℕ} [Fact p.Prime] {Y : Model K} {P : Y.Pt D} {ι : D →+* ℚ_[p]} {v : Place K}
  {J I : Type} [Fintype J] [Fintype I] (C : Y.SplitChart P ι v J)

/-- Postcompose only the chart isomorphism. The section remains at zero since
its old evaluation is the constant coefficient. -/
private def withVariables (e : MvPowerSeries J ℤ_[p] ≃ₐ[ℤ_[p]] MvPowerSeries I ℤ_[p])
    (he : ∀ i, constantCoeff (e.symm (MvPowerSeries.X i)) = 0) : Y.SplitChart P ι v I := by
  let := (stalkBase C.π C.y).toAlgebra
  have := LocallyOfFiniteType.isLocallyNoetherian C.π
  refine ⟨C.g, C.center, C.norm_eq, C.z, C.section_eq, C.generic_eq, C.fixed,
    C.chart.trans e, ?_⟩
  funext i
  apply Subtype.ext
  change (CenteredPoint.ofSection ℤ_[p] C.section_eq rfl).completedEval
    (C.chart.ringEquiv.symm (e.symm (MvPowerSeries.X i))) = 0
  rw [← C.chart.evalSeries_pointEquiv, C.origin, evalSeries_zero, he, map_zero]

private theorem series_withVariables
    (e : MvPowerSeries J ℤ_[p] ≃ₐ[ℤ_[p]] MvPowerSeries I ℤ_[p])
    (he : ∀ i, constantCoeff (e.symm (MvPowerSeries.X i)) = 0) (a : Y.returnSubmonoid P) (i : I) :
    (C.withVariables e he).series a i =
      e (C.chart.coordEnd (Y.baseEnd_snd C.g a.val) (C.closed_fixed a)
        (e.symm (MvPowerSeries.X i))) := rfl

/-- Reindex the formal parameters without changing the model, prime, or section. -/
def reindex (e : J ≃ I) : Y.SplitChart P ι v I :=
  C.withVariables (renameEquiv ℤ_[p] e) fun i ↦ by
    change constantCoeff (rename e.symm (MvPowerSeries.X i : MvPowerSeries I ℤ_[p])) = 0
    rw [rename_X, constantCoeff_X]

theorem series_reindex (e : J ≃ I) (a : Y.returnSubmonoid P) (i : I) :
    (C.reindex e).series a i = rename e (C.series a (e.symm i)) := by
  rw [reindex, series_withVariables]
  change rename e (C.chart.coordEnd (Y.baseEnd_snd C.g a.val) (C.closed_fixed a)
    (rename e.symm (MvPowerSeries.X i))) = _
  rw [rename_X]
  rfl

theorem jacobian_reindex (e : J ≃ I) (a : Y.returnSubmonoid P) :
    jacobian ((C.reindex e).series a) = Matrix.reindex e e (jacobian (C.series a)) := by
  ext i j
  rw [jacobian_apply, series_reindex, Matrix.reindex_apply, Matrix.submatrix_apply, jacobian_apply]
  have h := coeff_embDomain_rename e.toEmbedding (C.series a (e.symm i))
    (Finsupp.single (e.symm j) 1)
  rw [Finsupp.embDomain_single, show e.toEmbedding (e.symm j) = j from e.apply_symm_apply j] at h
  exact h

variable [DecidableEq J] (U : (Matrix J J ℤ_[p])ˣ)

/-- Change from old coordinates `x` to new coordinates `y` by `x = U y`.
The map on the completed ring therefore substitutes `U y` for `x`. -/
def changeBasis : Y.SplitChart P ι v J :=
  C.withVariables (linearEquiv U) fun i ↦ by
    rw [linearEquiv_symm_X, constantCoeff_linearSubst]

theorem series_changeBasis (a : Y.returnSubmonoid P) (i : J) :
    (C.changeBasis U).series a i =
      ((linearSubst (↑U⁻¹ : Matrix J J ℤ_[p]) i).subst (C.series a)).subst
        (linearSubst (U : Matrix J J ℤ_[p])) := by
  have := LocallyOfFiniteType.isLocallyNoetherian C.π
  rw [changeBasis, series_withVariables, linearEquiv_symm_X,
    C.chart.coordEnd_eq_subst (Y.baseEnd_snd _ _) (C.closed_fixed a) (C.constant a)]
  exact substAlgHom_apply (hasSubst_linearSubst _) _

/-- All return maps undergo the same conjugation, in geometric order. -/
theorem jacobian_changeBasis (a : Y.returnSubmonoid P) :
    jacobian ((C.changeBasis U).series a) =
      (↑U⁻¹ : Matrix J J ℤ_[p]) * jacobian (C.series a) * (U : Matrix J J ℤ_[p]) := by
  have hz (i : J) : constantCoeff
      ((linearSubst (↑U⁻¹ : Matrix J J ℤ_[p]) i).subst (C.series a)) = 0 :=
    constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero (C.constant a))
      (C.constant a) (constantCoeff_linearSubst _ i)
  rw [funext (C.series_changeBasis U a), jacobian_subst hz (constantCoeff_linearSubst _),
    jacobian_subst (constantCoeff_linearSubst _) (C.constant a),
    jacobian_linearSubst, jacobian_linearSubst]

/-- A simultaneous diagonalization together with the slope-one prime Jacobian
produces a diagonal split chart. Over the domain `ℤ_[p]`, cancellation of `p`
forces the conjugated divided matrix to be diagonal as well. -/
theorem exists_diagonal_changeBasis (μ : Y.returnSubmonoid P → J → ℤ_[p])
    (hμ : ∀ a, (↑U⁻¹ : Matrix J J ℤ_[p]) * jacobian (C.series a) *
      (U : Matrix J J ℤ_[p]) = Matrix.diagonal (μ a))
    (hp : ∃ A : Matrix J J ℤ_[p], IsUnit A.det ∧
      jacobian (C.series C.prime) = (p : ℤ_[p]) • A) :
    ∃ B : (C.changeBasis U).Diagonal, B.value = μ := by
  obtain ⟨A, hA, hJ⟩ := hp
  let T := (↑U⁻¹ : Matrix J J ℤ_[p]) * A * (U : Matrix J J ℤ_[p])
  have ht : Matrix.diagonal (μ C.prime) = (p : ℤ_[p]) • T := by
    rw [← hμ, hJ, Matrix.mul_smul, Matrix.smul_mul]
  have hdiag : T.IsDiag := by
    intro i j hij
    have h : Matrix.diagonal (μ C.prime) i j = (p : ℤ_[p]) * T i j :=
      congrArg (fun M ↦ M i j) ht
    rw [Matrix.diagonal_apply_ne _ hij] at h
    exact (mul_eq_zero.mp h.symm).resolve_left PadicInt.prime_p.ne_zero
  have hu : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp
    (((U⁻¹).isUnit.mul ((Matrix.isUnit_iff_isUnit_det A).mpr hA)).mul U.isUnit)
  rw [← hdiag.diagonal_diag, Matrix.det_diagonal] at hu
  refine ⟨⟨μ, fun a ↦ (C.jacobian_changeBasis U a).trans (hμ a), T.diag,
    fun i ↦ isUnit_of_dvd_unit (Finset.dvd_prod_of_mem T.diag (Finset.mem_univ i)) hu,
    fun i ↦ ?_⟩, rfl⟩
  exact (Matrix.diagonal_apply_eq (μ C.prime) i).symm.trans (congrArg (fun M ↦ M i i) ht)

#print axioms reindex
#print axioms series_reindex
#print axioms jacobian_reindex
#print axioms changeBasis
#print axioms series_changeBasis
#print axioms jacobian_changeBasis
#print axioms exists_diagonal_changeBasis
end TorsionFields.Geometry.Model.SplitChart
