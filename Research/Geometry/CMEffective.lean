import Lib.Shimura.AbelianScheme.Pairings
import Lib.Shimura.AbelianScheme.CMRationalDivisionPoints
import Lib.General.Geometry.GeometricPoints

/-! Scheme-theoretic section tests for estimates in the Picard group. -/
noncomputable section
namespace TorsionFields.Geometry.CMModel
open AlgebraicGeometry CategoryTheory New
open scoped MonoidalCategory

variable {k : Type} [Field k]

/-- Some representative of the class has a nonzero global section. -/
def Effective {A : Over (Spec (.of k))} (c : Pic A.left) : Prop :=
  ∃ (ι : Type) (L : LineBundle A.left ι), L.picClass = c ∧ ∃ x : L.H0 k, x ≠ 0

/-- A translated comparison of two classes, not an antisymmetric order. -/
def Bounded {A : Over (Spec (.of k))} (b c : Pic A.left) : Prop := Effective (A := A) (c-b)

/-- One operational threshold works for all prime-to-characteristic integers,
not merely for those of a specified prime power. -/
def Separates {A B : Over (Spec (.of k))} [IsAbelianScheme A] [IsAbelianScheme B]
    (M : Pic A.left) (L : Pic B.left) (t : ℕ) : Prop :=
  ∀ (n : ℕ), (n : k) ≠ 0 → ∀ f : A ⟶ B, IsAdditive f →
    (∀ x : 𝟙_ _ ⟶ A, n • x = 0 → x ≫ f = 0) →
    Bounded (A := A) (t • (L.pull f.left)) (n^2 • M) → f = 0

end TorsionFields.Geometry.CMModel
