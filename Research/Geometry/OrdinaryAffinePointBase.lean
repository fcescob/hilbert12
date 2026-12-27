import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace TorsionFields.Geometry.Disk
open KaehlerDifferential

variable {p : ℕ} [Fact p.Prime] {A J : Type} [CommRing A] [Algebra ℤ_[p] A]

/-- Rows of the divided Frobenius differential in a frame of coordinate differentials. -/
noncomputable def ordinaryAffineMatrix [Fintype J] [DecidableEq J] (t g : J → A)
    (b : Module.Basis J A Ω[A⁄ℤ_[p]]) : Matrix J J A :=
  Matrix.diagonal (fun i => t i ^ (p - 1)) +
    Matrix.of fun i j => b.repr (D ℤ_[p] A (g i)) j

end TorsionFields.Geometry.Disk
