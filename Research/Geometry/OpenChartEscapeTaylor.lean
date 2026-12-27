import Research.Geometry.OpenChart
import Mathlib.RingTheory.RingHom.FaithfullyFlat

/-! Taylor expansion from the original model to an ordinary chart. -/
noncomputable section
namespace TorsionFields.Geometry.Model.OpenChart
open AlgebraicGeometry CategoryTheory NumberField IsLocalRing ReturnComparison OpenDisk

variable {K : Type} [Field K] [NumberField K] {Y : Model K} {v : Place K}
  {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [CharZero O] [IsAdicComplete (maximalIdeal O) O] {J : Type} [Fintype J]
  (C : Y.OpenChart v p O J)

local notation "A" => (C.X.presheaf.stalk C.y)
local notation "Â" => AdicCompletion (maximalIdeal A) A

/-- Pull a germ back along the flat projection, then complete and take coordinates. -/
def taylor : Y.X.presheaf.stalk (C.q C.y) →+* R O J :=
  (C.chart.ringEquiv.toRingHom.comp (algebraMap A Â)).comp (C.q.stalkMap C.y).hom

private lemma flat_stalkMap_injective {X Z : Scheme.{0}} (f : X ⟶ Z) [Flat f] (x : X) :
    Function.Injective (f.stalkMap x).hom := by
  let := (f.stalkMap x).hom.toAlgebra
  have : Module.Flat (Z.presheaf.stalk (f x)) (X.presheaf.stalk x) := Flat.stalkMap f x
  have : IsLocalHom (algebraMap (Z.presheaf.stalk (f x)) (X.presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom (f.stalkMap x).hom)
  have hf : (f.stalkMap x).hom.FaithfullyFlat := Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact hf.injective

/-- Both the local flat base change and the completion of a Noetherian stalk are faithful. -/
theorem taylor_injective : Function.Injective C.taylor :=
  (C.chart.ringEquiv.injective.comp (AdicCompletion.of_injective (maximalIdeal A) A)).comp
    (flat_stalkMap_injective C.q C.y)

/-- The Taylor map represents the formal point projected to the original model. -/
theorem sp_taylor : sp C.taylor ≫ Y.X.fromSpecStalk (C.q C.y) = C.chart.formalPoint ≫ C.q := by
  rw [taylor, sp_comp, Category.assoc, Disk.Chart.formalPoint, Category.assoc]
  exact congrArg (_ ≫ ·) (Scheme.SpecMap_stalkMap_fromSpecStalk C.q (x := C.y))

#print axioms taylor
#print axioms taylor_injective
#print axioms sp_taylor
end TorsionFields.Geometry.Model.OpenChart
