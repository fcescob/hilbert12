import Research.Geometry.Base
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.RingTheory.Frobenius

noncomputable section
namespace TorsionFields.Geometry
open NumberField IntermediateField AlgebraicGeometry CategoryTheory
open scoped Classical
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- Congruence at one prime over `v`; no unramifiedness is included. -/
def FrobAt (v : Place K) (w : Place L) (σ : Gal(L/K)) : Prop :=
  w.asIdeal.LiesOver v.asIdeal ∧ ∀ z : 𝓞 L, σ • z - z ^ norm v ∈ w.asIdeal

namespace Model
variable (Y : Model K)

def Returns {E : Type} [Field E] [Algebra K E] (P : Y.Pt E) (v : Place K) : Prop :=
  ∃ n : ℕ, 0 < n ∧ Y.act (primeId v ^ n) P = P

def Compares (P : Y.Pt L) (v : Place K) : Prop :=
  ∀ (w : Place L) (σ : Gal(L/K)), FrobAt v w σ →
    Y.act (primeId v) P = Y.change σ.toAlgHom P

variable [Algebra K ℂ]

def Descends (P : Y.Pt ℂ) (E : IntermediateField K ℂ) : Prop :=
  ∃ Q : Y.Pt E, Y.change E.val Q = P

end Model
end TorsionFields.Geometry
