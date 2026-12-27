import Universal.PhaseOrbit
import Universal.Cone

/-! A fixed family of circular packets. No number field, class field, prime
of a number field or reciprocity map enters the definition of the wave.
A separate, rational auxiliary prime labels each packet. -/
noncomputable section
namespace TorsionFields.RayWave
open scoped Classical
open Finset

structure Packet where
  k : ℕ
  hk : 2 ≤ k
  u : Word k

namespace Packet
variable (P : Packet)

def width := 4 * P.k.factorial
instance width_ne : NeZero P.width := ⟨Nat.mul_ne_zero (by decide) (Nat.factorial_ne_zero _)⟩

abbrev Tag := ↥(rootsOfUnity P.width ℂ)
scoped instance tagFintype : Fintype P.Tag := Fintype.ofFinite _

/-- The Galois orbit of a frequency under multiplication by units. -/
def twist (a : (ZMod P.width)ˣ) : Word P.k :=
  (P.u.1,fun j => ⟨(P.u.2 j).1, (a.val.val : ZMod (P.u.2 j).1.m) * (P.u.2 j).2⟩)

def value (X : ℂ) (z : P.Tag) : ℂ :=
  ∑ a : (ZMod P.width)ˣ, weight X (P.twist a) * z.val.val ^ a.val.val

variable {K : Type} [Field K] [Algebra K ℂ] (x : K) (hx : ‖algebraMap K ℂ x‖ < 1)

abbrev character : Gal(ℂ/K) →* ℂ := modeHom x hx P.u

end Packet

open scoped Packet

/-- Any exhaustive stream of words, with distinct auxiliary primes and an
embedding of the packet rotations into the corresponding residue units. -/
structure Code where
  packet : ℕ → Packet
  exhaustive : Function.Surjective packet
  prime : ℕ → ℕ
  isPrime : ∀ i, (prime i).Prime
  distinct : Function.Injective prime
  encode : ∀ i, (packet i).Tag →* (ZMod (prime i))ˣ
  faithful : ∀ i, Function.Injective (encode i)

namespace Code
variable (C : Code)

instance neZeroPrime (i : ℕ) : NeZero (C.prime i) := ⟨(C.isPrime i).ne_zero⟩

abbrev Labels := ∀ i, (C.packet i).Tag

def residue (i : ℕ) (a : (C.packet i).Tag) := C.prime i * (C.encode i a).val.val

def Hit (n i : ℕ) (a : (C.packet i).Tag) : Prop := n ≡ C.residue i a [MOD C.prime i ^ 2]

/-- Selected primes occur once, and their unit parts specify the rotations.
All other primes in the stream have valuation zero or at least two. -/
def Mark (S : Finset ℕ) (z : C.Labels) (n : ℕ) :=
  0 < n ∧ (∀ i ∈ S, C.Hit n i (z i)) ∧ (∀ i ∉ S, C.prime i ∣ n → C.prime i ^ 2 ∣ n)

/-- Multiplication composes labels without activating new frequencies. -/
def Multiplier (S : Finset ℕ) (z : C.Labels) (b : ℕ) :=
  0 < b ∧ (∀ i ∈ S, (b : ZMod (C.prime i)) = (C.encode i (z i)).val) ∧
  (∀ i, C.prime i ∣ b → C.prime i ^ 2 ∣ b)

/-- The centered finite Fourier kernel for congruence modulo d. -/
def kernel (d : ℕ) (t : ℂ) : ℂ :=
  (∑ j ∈ range d, Complex.exp (2 * Real.pi * Complex.I * ((j:ℂ) - ↑(d/2 : ℕ)) / d * t)) / d

def scale (i : ℕ) (P : Packet) : ℚ := 1 / (2^(i+1) * (P.width:ℚ)^2)

def term (i : ℕ) (X t : ℂ) : ℂ :=
  (scale i (C.packet i) : ℂ) * ∑ a : (C.packet i).Tag,
    kernel (C.prime i ^ 2) (t - C.residue i a) * (C.packet i).value X a

def wave (X t : ℂ) : ℂ := ∑' i, C.term i X t

def sample (X : ℂ) (S : Finset ℕ) (z : C.Labels) : ℂ :=
  ∑ i ∈ S, (scale i (C.packet i) : ℂ) * (C.packet i).value X (z i)

end Code
end TorsionFields.RayWave
