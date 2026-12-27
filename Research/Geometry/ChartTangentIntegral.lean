import Research.Geometry.ChartTangent

/-! Integral comparison using tests on the uncompleted model. The same
global germs can be used at many primes: their generizations control the
matrix over `D`, and generation of the centered section ideal controls the
integral Jacobian, independently of the chosen complete coordinates. -/
noncomputable section
namespace TorsionFields.Geometry.Model
open AlgebraicGeometry CategoryTheory IsLocalRing TrivSqZeroExt
open ReturnComparison Disk Rigidity.Chart TangentMatrix
open scoped Classical Matrix

variable {K D : Type} [Field K] [NumberField K] [Field D] [Algebra K D]
  {p : ℕ} [Fact p.Prime] {Y : Model K} {P : Y.Pt D} {ι : D →+* ℚ_[p]} {v : Place K}
  {J : Type} [Fintype J]

/-- The global matrix of derivatives of a fixed family of functions. -/
def tangentTests (Y : Model K) (P : Y.Pt D) (B : Module.Basis J D (Y.TangentSpace P))
    (f : J → Y.X.presheaf.stalk (Y.tangentPoint P)) : Matrix J J D :=
  Matrix.of fun i j => (B j).val (f i)

namespace SplitChart
variable (C : Y.SplitChart P ι v J)
local notation "κ" => (PadicInt.Coe.ringHom (p := p))

abbrev pullTest : C.Test →+* C.Germ := (C.projection.stalkMap C.y).hom
abbrev genericTest : C.Test →+* Y.X.presheaf.stalk (Y.tangentPoint P) :=
  (Y.X.presheaf.stalkSpecializes C.specializes).hom

/-- Subtract the value on the integral section, not just its reduction. -/
def centered (r : C.Germ) : C.Germ := r - stalkBase C.π C.y (sectionEval C.z C.y rfl r)

lemma centered_mem (r : C.Germ) : C.centered r ∈ RingHom.ker (sectionEval C.z C.y rfl) := by
  rw [RingHom.mem_ker, centered, map_sub, sectionEval_stalkBase C.section_eq, sub_self]

lemma taylor_centered (r : C.Germ) : C.taylor (C.centered r) =
    C.taylor r - MvPowerSeries.C (MvPowerSeries.constantCoeff (C.taylor r)) := by
  rw [centered, map_sub, taylor_base, taylor_constant]

/-- Linear coefficients of any system of actual local functions. -/
def testJacobian (r : J → C.Germ) : Matrix J J ℤ_[p] :=
  jacobian (fun i => C.taylor (r i))

lemma testJacobian_centered (r : J → C.Germ) :
    C.testJacobian (fun i => C.centered (r i)) = C.testJacobian r := by
  ext i j
  simp [testJacobian, jacobian_apply, taylor_centered, MvPowerSeries.coeff_C]

variable [DecidableEq J]

/-- Generating the section ideal suffices. No formal chart coefficients are
required in this hypothesis. -/
theorem testJacobian_isUnit (r : J → C.Germ)
    (hspan : RingHom.ker (sectionEval C.z C.y rfl) ≤
      Ideal.span (Set.range fun i => C.centered (r i))) : IsUnit (C.testJacobian r) := by
  obtain ⟨s, hs⟩ := C.exists_unimodular_germs
  rw [← C.testJacobian_centered]
  refine ChartTangent.unimodular_of_span hs ?_ ?_
  · intro j
    rw [taylor_constant]
    exact RingHom.mem_ker.mp (C.centered_mem _)
  · intro i
    have h := Ideal.mem_map_of_mem C.taylor (hspan (C.centered_mem (s i)))
    rw [Ideal.map_span, ← Set.range_comp, taylor_centered] at h
    exact h

variable (B : Module.Basis J D (Y.TangentSpace P))

/-- The first-jet reading agrees with the global derivative on every test
at the image of the reduction. -/
theorem comparison_read (r : C.Test) (j : J) :
    (C.jetEval ((C.comparison B).col j) (C.pullTest r)).snd = ι ((B j).val (C.genericTest r)) := by
  have he : C.genericJet ((C.comparison B).col j) =
      sp ((Dual.change ι 1).comp (dualHom (B j))) ≫ Y.X.fromSpecStalk (Y.tangentPoint P) := by
    rw [comparison_col, sp_comp, Category.assoc]
    rfl
  have h := C.read_germ C.specializes _ he r
  rw [pullTest, h, RingHom.comp_apply, Dual.change_snd, one_mul]
  rfl

theorem testJacobian_comparison (r : J → C.Test) :
    (C.testJacobian (fun i => C.pullTest (r i))).map κ * C.comparison B =
      (Y.tangentTests P B (fun i => C.genericTest (r i))).map ι := by
  ext i j
  exact C.comparison_read B (r i) j

/-- The comparison has an integral inverse as soon as both systems of
readings are integral bases. -/
theorem comparison_integral_of_jacobian (r : J → C.Test)
    (hJ : IsUnit (C.testJacobian (fun i => C.pullTest (r i))))
    (G : Matrix J J ℤ_[p]) (hG : IsUnit G)
    (hread : G.map κ = (Y.tangentTests P B (fun i => C.genericTest (r i))).map ι) :
    ∃ U : (Matrix J J ℤ_[p])ˣ, U.val.map κ = C.comparison B := by
  refine ⟨hJ.unit⁻¹ * hG.unit, ?_⟩
  apply (hJ.map (κ).mapMatrix).mul_left_cancel
  rw [RingHom.mapMatrix_apply, C.testJacobian_comparison, ← Matrix.map_mul]
  change (hJ.unit * (hJ.unit⁻¹ * hG.unit)).val.map κ = _
  rw [mul_inv_cancel_left, hG.unit_spec, hread]

/-- Spreading criterion. The generic germs `f` and their derivative matrix
are fixed globally. Locally it suffices to extend them to `r`, generate the
section ideal after centering, and have a unit matrix of integral readings. -/
theorem comparison_integral (f : J → Y.X.presheaf.stalk (Y.tangentPoint P)) (r : J → C.Test)
    (hf : ∀ i, C.genericTest (r i) = f i)
    (hspan : RingHom.ker (sectionEval C.z C.y rfl) ≤
      Ideal.span (Set.range fun i => C.centered (C.pullTest (r i))))
    (G : Matrix J J ℤ_[p]) (hG : IsUnit G)
    (hread : G.map κ = (Y.tangentTests P B f).map ι) :
    ∃ U : (Matrix J J ℤ_[p])ˣ, U.val.map κ = C.comparison B := by
  refine C.comparison_integral_of_jacobian B r (C.testJacobian_isUnit _ hspan) G hG ?_
  rw [hread, funext hf]

/-- The resulting integral conjugacy holds at once for all returns. In
particular integrality of the return matrices is a consequence, not input. -/
theorem comparison_conjugates (U : (Matrix J J ℤ_[p])ˣ) (hU : U.val.map κ = C.comparison B)
    (a : Y.returnSubmonoid P) :
    (U⁻¹.val * jacobian (C.series a) * U.val).map κ = (Y.tangentMatrix P B a).map ι := by
  rw [mul_assoc, Matrix.map_mul, Matrix.map_mul, hU, C.comparison_intertwines,
    ← mul_assoc, ← hU, ← Matrix.map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    Matrix.map_one _ (map_zero _) (map_one _), one_mul]

#print axioms testJacobian_isUnit
#print axioms testJacobian_comparison
#print axioms comparison_integral
#print axioms comparison_conjugates
end SplitChart
end TorsionFields.Geometry.Model
