import Hilbert12

/-! Read a ray-class component of an algebraic input without a choice of a field
containing the target. States use only an integral ideal and a polynomial over the base.
The threshold quantifies away bad reduction of the input and collisions of conjugates. -/
noncomputable section
namespace TorsionFields.Combined
open NumberField Hilbert12 Polynomial
open scoped Classical

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]

def SameRay (m : Modulus K) (I J : Ideal (𝓞 K)) : Prop :=
  ∃ a b : PrimeTo m, a.val = I ∧ b.val = J ∧ idealClass m a = idealClass m b

/-- Congruence with zero at some prime over `P`, detected by constant terms. -/
def SmallAt (P : Ideal (𝓞 K)) (d : ℂ) : Prop :=
  ∀ f : (𝓞 K)[X], f.eval₂ ((algebraMap K ℂ).comp (algebraMap (𝓞 K) K)) d = 0 →
    f.coeff 0 ∈ P

/-- The polynomial identities of `z` define the finite set of allowed states. -/
def RootOf (K : Type) [Field K] [Algebra K ℂ] (z y : ℂ) : Prop :=
  ∀ f : K[X], aeval z f = 0 → aeval y f = 0

abbrev Node (K : Type) [Field K] [NumberField K] := Ideal (𝓞 K) × K[X]

def Step (m : Modulus K) (z : ℂ) (B : ℕ) (u w : Node K) : Prop :=
  RootOf K z (aeval z u.2) ∧ RootOf K z (aeval z w.2) ∧
  ∃ P : PrimeTo m, P.val.absNorm.Prime ∧ B < P.val.absNorm ∧
    SameRay m (P.val * u.1) w.1 ∧ SmallAt P.val (aeval z w.2 - (aeval z u.2)^P.val.absNorm)

/-- The stable component at an ideal. The zero-length path is allowed. -/
def Hit (m : Modulus K) (z : ℂ) (I : Ideal (𝓞 K)) (y : ℂ) : Prop :=
  ∀ B : ℕ, ∃ w : Node K, Relation.ReflTransGen (Step m z B) (1, X) w ∧
    SameRay m w.1 I ∧ aeval z w.2 = y

/-- No multiplicity from the possibly redundant polynomial representations of a state. -/
def fiber (m : Modulus K) (z : ℂ) (I : Ideal (𝓞 K)) : Set ℂ := {y | Hit m z I y}

def distinctMean (s : Set ℂ) : ℂ :=
  (∑ᶠ y ∈ s, y) / (s.ncard : ℂ)

def beam (m : Modulus K) (z : ℂ) (I : Ideal (𝓞 K)) : ℂ :=
  distinctMean (fiber m z I)

end TorsionFields.Combined
