import Universal.Budget
import DivisionFrobenius.Character29

/-! Auxiliary statements for the quantitative transfer. The number field in a
resolvent is an actual embedded subfield; the character on it is the restriction
of the character of the complex automorphism group. -/

noncomputable section
namespace TorsionFields.Budget
open Module NumberField DivisionFrobenius DivisionFrobenius.Character29
open DivisionFrobenius.Families
open scoped Classical

/-- The basis estimate used by the resolvent calculation. -/
def HouseBasis (L : Type) [Field L] [NumberField L] : Prop :=
  ∃ v : Fin (finrank ℚ L) → L, LinearIndependent ℚ v ∧ (∀ i, IsIntegral ℤ (v i)) ∧
    ∀ i (φ : L →+* ℂ), ‖φ (v i)‖ ≤ Real.sqrt |(NumberField.discr L : ℝ)|

def SmallEigen (E : Type) [Field E] [Algebra E ℂ] (r T : ℕ) (χ : Gal(ℂ/E) → ℂ) : Prop :=
  ∃ z : ℂ, z ≠ 0 ∧ IsIntegral ℤ z ∧ (∀ τ : RingAut ℂ, ‖τ z‖ ≤ (r:ℝ)*T) ∧
    ∀ σ : Gal(ℂ/E), σ z = χ σ * z

abbrev Kernel (K : Type) [Field K] [NumberField K] [Algebra K ℂ] (n : ℕ)
    (d : DigitArray.Div (len n)) := H (family (K := K) n).cyc d

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]

def KbarEigen {n : ℕ} (d : DigitArray.Div (len n)) (r T : ℕ)
    (ψ : Kernel K n d →* ℂˣ) : Prop :=
  ∃ z : Kb K, z ≠ 0 ∧ IsIntegral ℤ z ∧ (∀ τ : Kb K →+* ℂ, ‖τ z‖ ≤ (r:ℝ)*T) ∧
    ∀ σ : Kernel K n d, ((σ.val z : Kb K) : ℂ) = (ψ σ : ℂ) * (z : ℂ)

/-- A non-quadratic primary factor and the sign correction contributed by it. -/
def PrimaryPiece (K : Type) [Field K] [Algebra K ℂ] (r T p : ℕ)
    (χ : Gal(ℂ/K) → ℂ) : Prop :=
  ∃ (s : Seed K r T) (z : ℂ) (b : K), b ≠ 0 ∧ z^2 = algebraMap K ℂ b ∧
    IsIntegral ℤ z ∧ (∀ τ : RingAut ℂ, ‖τ z‖ ≤ (r:ℝ)*T) ∧ (p ≠ 2 → z = 1) ∧
    ∀ σ : Gal(ℂ/K), χ σ = phaseOf s.root σ.toRingEquiv * (σ z / z)

end TorsionFields.Budget
