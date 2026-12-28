import Research.Combined.GroundBooks

noncomputable section
namespace TorsionFields.Combined
open NumberField Hilbert12 Atlas.PointAssembly ArithmeticFormula

variable {K : Type} [Field K] [NumberField K]

/-- `I` integral and in the same signed ideal class as `J`. -/
def Matches (m : Modulus K) (J : Fractional K) (I : Ideal (𝓞 K)) : Prop :=
  ∃ x : FractionalAway m, fractionalIdealValue x = J ∧
    ∃ a : PrimeTo m, a.val = I ∧ (QuotientGroup.mk' (PrincipalRay m)) x = idealClass m a

/-- The label of a signed ideal record exposes a modulus and a class, not its values. -/
def Reads (n : ℕ) (m : Modulus K) (I : Ideal (𝓞 K)) : Prop :=
  scalarPairIdeal (record K n 2) (record K n 3) = (m.finite : Fractional K) ∧
  (∀ v : K →+* ℝ, 0 < v (record K n 4) ↔ v ∈ m.realPlaces) ∧
  Matches m (scalarPairIdeal (record K n 0) (record K n 1)) I

variable [Algebra K ℂ]

/-- A stopping rule at the identity class; no auxiliary field enters the test. -/
def Separates (m : Modulus K) (z : ℂ) : Prop :=
  ∀ I : Ideal (𝓞 K), I ∈ PrimeTo m → beam m z I = beam m z 1 → SameRay m I 1

def firstLevel (u : ℕ → ℂ) (m : Modulus K) : ℕ := least (fun j => Separates m (u j))

def selected (u : ℕ → ℂ) (m : Modulus K) (I : Ideal (𝓞 K)) := beam m (u (firstLevel u m)) I

end TorsionFields.Combined
