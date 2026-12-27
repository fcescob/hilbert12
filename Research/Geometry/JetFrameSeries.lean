import Research.Geometry.ChartDiagonalGlobalRank
import Research.Geometry.StableImage
import Research.Geometry.SplitChartExistence

/-! Return substitutions at an `F`-point of the geometric fiber. The field
is arbitrary and no smoothness away from the point is needed. -/
noncomputable section
namespace TorsionFields.Geometry.Model
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
open Disk MvPowerSeries

variable {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F]
  (Y : Model K) (Z : Y.Pt F)

abbrev JetChart (J : Type) :=
  Disk.Chart (pullback.snd Y.π (genericMap K F)) (Y.geometricPoint Z) J

lemma jetSection_base : Y.geometricSection Z ≫ pullback.snd Y.π (genericMap K F) = 𝟙 _ :=
  pullback.lift_snd ..

lemma jetSection_fst : Y.geometricSection Z ≫ pullback.fst Y.π (genericMap K F) = Z.val :=
  pullback.lift_fst ..

lemma jetPoint_fst : pullback.fst Y.π (genericMap K F) (Y.geometricPoint Z) = Y.tangentPoint Z :=
  congrArg (fun f : Spec (.of F) ⟶ Y.X => f (closedPoint F)) (Y.jetSection_fst Z)

lemma jetSection_fixed (a : Y.returnSubmonoid Z) :
    Y.geometricSection Z ≫ Y.geometricEnd F a.val = Y.geometricSection Z := by
  rw [← geometricSection_act, show Y.act a.val Z = Z from a.property]

lemma jetPoint_fixed (a : Y.returnSubmonoid Z) :
    Y.geometricEnd F a.val (Y.geometricPoint Z) = Y.geometricPoint Z := by
  rw [← geometricPoint_act, show Y.act a.val Z = Z from a.property]

variable {J : Type} [Fintype J] (C : Y.JetChart Z J)

/-- Pullbacks of the formal variables in a generic chart. -/
def jetSeries (a : Y.returnSubmonoid Z) (j : J) : MvPowerSeries J F :=
  C.coordEnd (Y.baseEnd_snd (genericMap K F) a.val) (Y.jetPoint_fixed Z a) (MvPowerSeries.X j)

lemma jetSeries_constant (a : Y.returnSubmonoid Z) (j : J) :
    constantCoeff (Y.jetSeries Z C a j) = 0 := by
  have := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd Y.π (genericMap K F))
  refine C.coordEnd_constantCoeff_X (Y.jetSection_base Z) rfl ?_ (Y.baseEnd_snd _ _)
    (Y.jetPoint_fixed Z a) (Y.jetSection_fixed Z a) j
  have : Subsingleton (maximalIdeal F) := by rw [maximalIdeal_eq_bot]; infer_instance
  exact Subsingleton.elim _ _

lemma jetSeries_subst (a : Y.returnSubmonoid Z) (f : MvPowerSeries J F) :
    C.coordEnd (Y.baseEnd_snd (genericMap K F) a.val) (Y.jetPoint_fixed Z a) f =
      f.subst (Y.jetSeries Z C a) := by
  have := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd Y.π (genericMap K F))
  exact C.coordEnd_eq_subst (Y.baseEnd_snd _ _) (Y.jetPoint_fixed Z a)
    (Y.jetSeries_constant Z C a) f

lemma jetSeries_mul (a b : Y.returnSubmonoid Z) (j : J) :
    Y.jetSeries Z C (a*b) j = (Y.jetSeries Z C b j).subst (Y.jetSeries Z C a) := by
  let r (a : Y.returnSubmonoid Z) := C.coordEnd (Y.baseEnd_snd _ a.val) (Y.jetPoint_fixed Z a)
  have he : r (a*b) = (r a).comp (r b) := by
    unfold r
    rw [← C.coordEnd_comp]
    simp only [Submonoid.coe_mul, Y.baseEnd_mul]
  change r (a*b) _ = _
  rw [he, AlgHom.comp_apply]
  exact Y.jetSeries_subst Z C a _

lemma jetSeries_commute (a b : Y.returnSubmonoid Z) (j : J) :
    (Y.jetSeries Z C a j).subst (Y.jetSeries Z C b) =
      (Y.jetSeries Z C b j).subst (Y.jetSeries Z C a) := by
  rw [← Y.jetSeries_mul, ← Y.jetSeries_mul, mul_comm]

#print axioms jetSeries_constant
#print axioms jetSeries_subst
#print axioms jetSeries_commute
end TorsionFields.Geometry.Model
