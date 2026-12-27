import Research.Geometry.CoprimeLifting
import Mathlib.AlgebraicGeometry.ResidueField

/-! Points of height one, and ramification detected on actual local rings.
We use the residue degrees also at points which are not closed. -/
noncomputable section
namespace TorsionFields.Geometry.VerticalBranch
open AlgebraicGeometry CategoryTheory IsLocalRing CoprimeLifting TopologicalSpace

variable {X Y Z : Scheme.{0}}

lemma residueDegree_comp (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    (f ≫ g).residueDegree x = g.residueDegree (f x) * f.residueDegree x := by
  unfold Scheme.Hom.residueDegree
  rw [Scheme.residueFieldMap_comp]
  exact fieldDegree_comp _ _

/-- No ramification at a codimension-one point. In characteristic zero
there is no separate residue inseparability condition. -/
def Clear (f : X ⟶ Y) (x : X) : Prop :=
  (maximalIdeal (Y.presheaf.stalk (f x))).map (f.stalkMap x).hom = maximalIdeal (X.presheaf.stalk x)

/-- A height-one point is the immediate specialization of the generic point. -/
def HeightOne [IsIntegral X] (x : X) : Prop := x ≠ genericPoint X ∧
  ∀ y : X, y ⤳ x → y = genericPoint X ∨ y = x

/-- Branch *values*, not ramification points. -/
def branch [IsIntegral Y] (f : X ⟶ Y) : Set Y :=
  {y | HeightOne y ∧ ∃ x : X, f x = y ∧ ¬ Clear f x}

lemma notMem_branch_iff [IsIntegral Y] {f : X ⟶ Y} {y : Y} (hy : HeightOne y) :
    y ∉ branch f ↔ ∀ x : X, f x = y → Clear f x := by
  simp [branch,hy]

end TorsionFields.Geometry.VerticalBranch
