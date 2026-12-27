import Research.Geometry.Base
import Universal.Artin

/-! Ray-monoid equivalence in the gcd form of Borger--de Smit, §4.
A common divisor `d` is the gcd with the modulus, since the two co-factors
are required to be prime to the remaining modulus. There is no restriction
on the infinite part. -/
noncomputable section
namespace TorsionFields.Geometry
open Hilbert12 NumberField IntermediateField
open scoped Classical nonZeroDivisors
variable {K : Type} [Field K] [NumberField K]

def awayId {m : Modulus K} (a : PrimeTo m) : Id K :=
  ⟨a.val,mem_nonZeroDivisors_iff_ne_zero.mpr a.property.1⟩

def Related (m : Modulus K) (a b : Id K) : Prop :=
  ∃ (d : Id K) (r : Modulus K), m.finite = d.val * r.finite ∧ m.realPlaces = r.realPlaces ∧
    ∃ (u v : PrimeTo r), a = d * awayId u ∧ b = d * awayId v ∧ idealClass r u = idealClass r v

namespace Model
variable (Y : Model K) [Algebra K ℂ]

def Period (m : Modulus K) (P : Y.Pt ℂ) : Prop :=
  ∀ a b, Related m a b → Y.act a P = Y.act b P

def Periodic (P : Y.Pt ℂ) : Prop := ∃ m, Y.Period m P

def periodicField : IntermediateField K ℂ := Y.fieldOf Y.Periodic

theorem periodicField_le (L : IntermediateField K ℂ) :
    Y.periodicField ≤ L ↔ ∀ P, Y.Defined P → Y.Periodic P → Y.pointField P ≤ L :=
  Y.fieldOf_le_iff _ _

end Model
end TorsionFields.Geometry
