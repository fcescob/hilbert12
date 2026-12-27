import Universal.Budget
import Universal.LocalFrobenius

/-! The auxiliary integers, the simultaneous finite Galois extension used in the proof,
and the tuple map. Neither the integer nor the residue computation depends on the extension. -/
noncomputable section
namespace TorsionFields.Ground
open NumberField IsDedekindDomain
open scoped Classical
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {k : ℕ} {x : K}

/-- The nonzero ground integer excluding primes where one of the radicands
is a non-unit. Its defining equation is independent of root extractions. -/
def Exclusion (A : Budget.Data x) (p : Block k) (e : 𝓞 K) : Prop :=
  e ≠ 0 ∧ algebraMap K ℂ (e : K) = ∏ v : (ZMod p.m)ˣ,
    (8 * (A.D:ℂ))^k * (1 + p.arg (algebraMap K ℂ x) v)

def NormBound (A : Budget.Data x) (p : Block k) (e : 𝓞 K) : Prop :=
  (Algebra.norm ℤ e).natAbs ≤ (2 * (8*A.H)^k)^(Module.finrank ℚ K * Nat.totient p.m)

/-- Auxiliary field required for the local calculation of one phase. -/
def Holds (x : K) (p : Block k) (E : IntermediateField K ℂ) : Prop :=
  principal p.m ∈ E ∧ ∀ v, p.root (algebraMap K ℂ x) 1 v ∈ E

def modulus (n : ℕ) (a : Fin k → Block k) : ℕ :=
  Nat.lcm (Nat.lcm 4 n) (Finset.univ.lcm fun i => (a i).m)

/-- An orbit is represented in the product via its label, cyclotomic motion, and
one shift per selected letter. Values are in the groups of roots, not abstract indices. -/
abbrev Entry (G : Type) (M : ℕ) (a : Fin k → Block k) :=
  G × (ZMod M)ˣ × ((i : Fin k) → ↥(rootsOfUnity (a i).m ℂ))

abbrev Product (L : IntermediateField K ℂ) := @Entry k Gal(L/K)

end TorsionFields.Ground
