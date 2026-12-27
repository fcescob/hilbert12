import Research.Geometry.OpenChartSpanBase
import Research.Geometry.OpenChartJet

/-! Rational finiteness of the linear return operators in any open chart
whose generic root descends to a number field. -/
noncomputable section
namespace TorsionFields.Geometry.Model.OpenChart
open AlgebraicGeometry CategoryTheory IsLocalRing ReturnComparison

variable {K : Type} [Field K] [NumberField K] {Y : Model K} {v : Place K}
  {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [CharZero O] [IsAdicComplete (maximalIdeal O) O] {J : Type} [Fintype J] [DecidableEq J]
  (C : Y.OpenChart v p O J) {F : Type} [Field F] [CharZero F] (i : O →+* F)

/-- The subspace cut out by formal velocities is allowed to be proper and
need not have a basis defined over the root field. -/
theorem finite_span_linear_of_point {D : Type} [Field D] [NumberField D] [Algebra K D]
    (Z : Y.Pt D) (e : D →+* F) (hr : sp i ≫ C.root = sp e ≫ Z.val) :
    Module.Finite ℚ (Submodule.span ℚ (Set.range fun a : C.returning => (C.linear a).map i)) := by
  let := e.toAlgebra
  let := (e.comp (algebraMap K D)).toAlgebra
  have : IsScalarTower K D F := IsScalarTower.of_algebraMap_eq' rfl
  let Q := Y.change (IsScalarTower.toAlgHom K D F) Z
  have hQ : Q.val = sp i ≫ C.root := hr.symm
  have hfix (a : C.returning) : Y.act a.val Q = Q := by
    apply Subtype.ext
    change Q.val ≫ Y.ψ a.val = Q.val
    rw [hQ, Category.assoc, (C.mem_returning_iff _).mp a.property]
  obtain ⟨u, hu, he⟩ := C.exists_jetTangent i Q hQ
  exact Y.finite_span_of_tangent_intertwiner Z (fun a : C.returning => (C.linear a).map i)
    (fun a => ⟨a.val, hfix a⟩) u hu (fun a => he a (hfix a))

theorem finite_span_linear (hr : ∃ (D : Type) (_ : Field D) (_ : NumberField D) (_ : Algebra K D)
    (Z : Y.Pt D) (e : D →+* F), sp i ≫ C.root = sp e ≫ Z.val) :
    Module.Finite ℚ (Submodule.span ℚ (Set.range fun a : C.returning => (C.linear a).map i)) := by
  obtain ⟨D, _, _, _, Z, e, he⟩ := hr
  exact C.finite_span_linear_of_point i Z e he

#print axioms finite_span_linear_of_point
#print axioms finite_span_linear
end TorsionFields.Geometry.Model.OpenChart
