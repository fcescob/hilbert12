import Research.Geometry.ChartTransport
import Research.Geometry.ChartGrid

/-! Stabilizers of points on a Lubin axis, computed on the integral parameter. -/
noncomputable section
namespace TorsionFields.Geometry.Model.SplitChart.Diagonal
open IsLocalRing LubinCoordinates

variable {K D : Type} [Field K] [NumberField K] [Field D] [Algebra K D]
  {p : ℕ} [Fact p.Prime] {Y : Model K} {P : Y.Pt D} {ι : D →+* ℚ_[p]} {v : Place K}
  {J : Type} [Fintype J] [DecidableEq J] {C : Y.SplitChart P ι v J} (B : C.Diagonal)
  {F R : Type} [Field F] [Algebra K F] [Algebra ℚ_[p] F] [Algebra ℤ_[p] F]
  [CommRing R] [IsDomain R] [ValuationRing R] [Algebra ℤ_[p] R] [Algebra R F]
  [IsScalarTower ℤ_[p] R F] [IsScalarTower ℤ_[p] ℚ_[p] F] [IsFractionRing R F]
  [IsLocalHom (algebraMap ℤ_[p] R)] [IsAdicComplete (maximalIdeal R) R]
  (i : D →ₐ[K] F) (hi : i.toRingHom = (algebraMap ℚ_[p] F).comp ι)

/-- Restriction to the generic point loses no information about the stabilizer
of an integral coordinate, even after taking a power of an automorphism. -/
theorem change_pow_axisPoint_iff (γ : Gal(F/K)) (τ : R ≃ₐ[ℤ_[p]] R)
    (hγτ : ∀ r, γ (algebraMap R F r) = algebraMap R F (τ r)) (n : ℕ) (j : J)
    (x : maximalIdeal R) :
    Y.change (γ ^ n).toAlgHom (C.toGeneric i hi (B.axisPoint j x)) =
      C.toGeneric i hi (B.axisPoint j x) ↔ (τ ^ n) x.val = x.val := by
  have he (r : R) : (γ ^ n) (algebraMap R F r) = algebraMap R F ((τ ^ n) r) := by
    induction n with
    | zero => rw [pow_zero, pow_zero]; rfl
    | succ n ih => rw [pow_succ', pow_succ', AlgEquiv.mul_apply, AlgEquiv.mul_apply, ih, hγτ]
  let y : maximalIdeal R := ⟨(τ ^ n) x.val, fun hu => x.property (isUnit_of_map_unit _ _ hu)⟩
  have hy : (B.axisPoint j x).baseChange (τ ^ n).toAlgHom = B.axisPoint j y :=
    Subtype.ext (B.axisPoint_aut (τ ^ n) j rfl)
  rw [← C.toGeneric_aut i hi (γ ^ n) (τ ^ n) he, hy, (C.toGeneric_injective i hi).eq_iff,
    (B.axisPoint_injective j).eq_iff, Subtype.ext_iff]

include hi in
/-- A moving second-level parameter obstructs divisibility by `p²` on its
axis. No splitting hypothesis on the model fiber is required. -/
theorem not_sq_dvd_value_of_moved (a : Y.returnSubmonoid P) (j : J)
    (x : maximalIdeal R) (σ : Gal(F/ℚ_[p])) (τ : R ≃ₐ[ℤ_[p]] R)
    (hx : (phi (B.unit j))^[2] x.val = 0)
    (hστ : ∀ r, σ (algebraMap R F r) = algebraMap R F (τ r))
    {n : ℕ} (hm : (τ ^ n) x.val ≠ x.val)
    (hfix : ∀ γ : Gal(F/K), (∀ d, γ (i d) = i d) → ∀ {Q : Y.Pt F},
      Y.act a.val Q = Y.change i P → Y.change (γ ^ n).toAlgHom Q = Q) :
    ¬ (p : ℤ_[p]) ^ 2 ∣ B.value a j := by
  intro ha
  have hQ := (C.toGeneric_act_iff i hi a.val (B.axisPoint j x)).mpr
    (B.axisPoint_second_eq_section a j hx ha)
  let γ := padicAutOverK i hi σ
  have hγ : ∀ d, γ (i d) = i d := AlgHom.congr_fun (padicAutOverK_comp i hi σ)
  exact hm ((B.change_pow_axisPoint_iff i hi γ τ hστ n j x).mp (hfix γ hγ hQ))

#print axioms change_pow_axisPoint_iff
#print axioms not_sq_dvd_value_of_moved
end TorsionFields.Geometry.Model.SplitChart.Diagonal
