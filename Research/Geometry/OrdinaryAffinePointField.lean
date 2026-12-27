import Research.Geometry.OrdinaryAffinePointBase
import Research.Geometry.DividedDetCoordinates

/-! Evaluation of the full affine divided Jacobian at a separating field point. -/

namespace TorsionFields.Geometry.Disk
open KaehlerDifferential

variable {A J : Type} [CommRing A] [Fintype J] [DecidableEq J]

/-- The coefficient of `dx` in the `j`-th basis direction can be evaluated by
any derivation which is dual to `dtⱼ` after scalar extension. -/
theorem eval_differential_coord {R L : Type} [CommRing R] [CommRing L] [Algebra R A]
    [Algebra R L] [Algebra A L] [IsScalarTower R A L] (t : J → A)
    (b : Module.Basis J A Ω[A⁄R]) (hb : ∀ i, b i = D R A (t i)) (j : J)
    (d : Derivation R L L) (hd : ∀ i, d (algebraMap A L (t i)) = if i = j then 1 else 0)
    (x : A) : algebraMap A L (b.repr (D R A x) j) = d (algebraMap A L x) := by
  have h := congrArg (d.compAlgebraMap A).liftKaehlerDifferential (b.sum_repr (D R A x))
  simp only [map_sum, map_smul, hb, Derivation.liftKaehlerDifferential_comp_D,
    Derivation.compAlgebraMap_apply, hd, Algebra.smul_def, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  exact h

variable {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] A]

/-- At every characteristic-`p` point where `t` becomes a separating transcendence
basis, the divided determinant evaluates to a nonzero element of the target field. -/
theorem ordinaryAffineMatrix_det_ne_zero_of_separable (L : Type) [Field L] [CharP L p]
    [Algebra ℤ_[p] L] [Algebra A L] [IsScalarTower ℤ_[p] A L]
    [Algebra ℤ_[p] (ZMod p)] [Algebra (ZMod p) L] [IsScalarTower ℤ_[p] (ZMod p) L]
    (t g : J → A) (b : Module.Basis J A Ω[A⁄ℤ_[p]]) (hb : ∀ i, b i = D ℤ_[p] A (t i))
    (ht : AlgebraicIndependent (ZMod p) (algebraMap A L ∘ t))
    [Algebra.IsSeparable (IntermediateField.adjoin (ZMod p) (Set.range (algebraMap A L ∘ t))) L] :
    algebraMap A L (ordinaryAffineMatrix (p := p) t g b).det ≠ 0 := by
  obtain ⟨d, hd, hdet⟩ := DividedDet.exists_partials_divided_det_ne_zero p ht
  rw [RingHom.map_det, RingHom.mapMatrix_apply]
  apply ne_of_eq_of_ne _ (hdet (algebraMap A L ∘ g))
  congr 1
  ext i j
  have h := eval_differential_coord t b hb j ((d j).restrictScalars ℤ_[p]) (fun i => hd i j) (g i)
  rw [Derivation.restrictScalars_apply] at h
  rw [ordinaryAffineMatrix, Matrix.map_apply, Matrix.add_apply, map_add, Matrix.of_apply, h,
    Matrix.add_apply, Matrix.of_apply]
  by_cases hij : i = j <;> simp [hij]

#print axioms eval_differential_coord
#print axioms ordinaryAffineMatrix_det_ne_zero_of_separable

end TorsionFields.Geometry.Disk
