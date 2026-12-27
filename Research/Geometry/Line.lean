import Research.Geometry.Base
import Mathlib.Algebra.Polynomial.Reverse

/-! An atlas presentation for the projective line. The transition is an
identity on affine test schemes, not just on algebraically closed points. -/
noncomputable section
namespace TorsionFields.Geometry
open AlgebraicGeometry CategoryTheory Polynomial

variable {A R : Type} [CommRing A] [CommRing R]

abbrev affine (A : Type) [CommRing A] := Spec (CommRingCat.of A)

def polyPoint (i : A →+* R) (s : R) : affine R ⟶ affine A[X] :=
  Spec.map (CommRingCat.ofHom (eval₂RingHom i s))

structure Line (A : Type) [CommRing A] where
  X : Scheme.{0}
  π : X ⟶ affine A
  l : affine (Polynomial A) ⟶ X
  r : affine (Polynomial A) ⟶ X
  [lopen : IsOpenImmersion l]
  [ropen : IsOpenImmersion r]
  left : l ≫ π = Spec.map (CommRingCat.ofHom Polynomial.C)
  right : r ≫ π = Spec.map (CommRingCat.ofHom Polynomial.C)
  cover : Set.range l ∪ Set.range r = Set.univ
  cross : ∀ (R : Type) [CommRing R] (i : A →+* R) (s t : R),
    polyPoint i s ≫ l = polyPoint i t ≫ r ↔ s * t = 1

attribute [instance] Line.lopen Line.ropen
namespace Line
variable (L : Line A)

abbrev leftPt (i : A →+* R) (s : R) : affine R ⟶ L.X := polyPoint i s ≫ L.l
abbrev rightPt (i : A →+* R) (s : R) : affine R ⟶ L.X := polyPoint i s ≫ L.r

/-- The extension of a monic polynomial at the chart at infinity has
coordinate `t^n/P.reverse(t)` wherever the denominator is a unit. -/
structure Extends (P : A[X]) (n : ℕ) (f : L.X ⟶ L.X) : Prop where
  over : f ≫ L.π = L.π
  left : ∀ (R : Type) [CommRing R] (i : A →+* R) (s : R),
    L.leftPt i s ≫ f = L.leftPt i (P.eval₂ i s)
  right : ∀ (R : Type) [CommRing R] (i : A →+* R) (s t : R),
    IsUnit (P.reverse.eval₂ i s) → t * P.reverse.eval₂ i s = s^n →
      L.rightPt i s ≫ f = L.rightPt i t

end Line
end TorsionFields.Geometry
