import Mathlib
import CircularDescent
import TorsionSeparation

/-! Sections 1–2: the literal formula. No arithmetic extension, choice of generators,
modulus or character enters the definition of the function. -/

noncomputable section
open Finset Complex
open scoped Classical
namespace TorsionFields

/-- Integer numerator arrays in the dyadic grid, with their two degree bounds. -/
structure Block (k : ℕ) where
  m : ℕ
  lo : 2 ≤ m
  hi : m ≤ k
  num : Fin (k+1) → Fin m → ℤ
  budget : (100 * k^3) * (∑ i, ∑ j, (num i j).natAbs) ≤ 8^k

variable {k : ℕ}

instance (p : Block k) : NeZero p.m := ⟨by have := p.lo; omega⟩

lemma Block.entry_le (p : Block k) (i : Fin (k+1)) (j : Fin p.m) :
    (p.num i j).natAbs ≤ 8^k := by
  have hk : 2 ≤ k := p.lo.trans p.hi
  have hp : 0 < 100 * k^3 := by positivity
  calc
    _ ≤ ∑ j, (p.num i j).natAbs := single_le_sum (f := fun j => (p.num i j).natAbs)
      (fun _ _ => Nat.zero_le _) (mem_univ j)
    _ ≤ ∑ i, ∑ j, (p.num i j).natAbs := single_le_sum
      (f := fun i => ∑ j, (p.num i j).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)
    _ ≤ _ := (Nat.le_mul_of_pos_left _ hp).trans p.budget

private def gridCode (p : Block k) :
    Σ m : Fin (k+1), Fin (k+1) → Fin m.val → Set.Icc (-(8^k : ℤ)) (8^k : ℤ) :=
  ⟨⟨p.m, Nat.lt_succ_of_le p.hi⟩, fun i j => ⟨p.num i j, by
    have hl : |p.num i j| ≤ (8^k : ℤ) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast p.entry_le i j
    exact abs_le.mp hl⟩⟩

instance : Fintype (Block k) := Fintype.ofInjective gridCode (by
  rintro ⟨m,l,h,a,b⟩ ⟨m',l',h',a',b'⟩ he
  have hm : m = m' := congrArg (fun z => z.1.val) he
  subst m'
  have he' := eq_of_heq (Sigma.mk.inj he).2
  have ha : a = a' := by
    funext i j
    exact congrArg Subtype.val (congrFun (congrFun he' i) j)
  subst a'; rfl)

def zeroBlock (hk : 2 ≤ k) : Block k := ⟨2, le_rfl, hk, fun _ _ => 0, by simp⟩

theorem card_pos (hk : 2 ≤ k) : 0 < Fintype.card (Block k) :=
  Fintype.card_pos_iff.mpr ⟨zeroBlock hk⟩

abbrev principal := Hilbert12.TorsionSeparation.principal
abbrev d := Hilbert12.TorsionSeparation.factorialCoeff

def Block.eval (p : Block k) (X T : ℂ) : ℂ :=
  (∑ i, ∑ j, (p.num i j : ℂ) * X^i.val * T^j.val) / (8:ℂ)^k

def Block.arg (p : Block k) (X : ℂ) (v : (ZMod p.m)ˣ) : ℂ :=
  p.eval X (principal p.m ^ v.val.val)

def Block.root (p : Block k) (X w : ℂ) (v : (ZMod p.m)ˣ) : ℂ :=
  exp (log (1 + w * p.arg X v) / (p.m : ℂ))

def Block.R (p : Block k) (X w : ℂ) (a : ZMod p.m) : ℂ :=
  Hilbert12.Circular.R (p.root X w) a

def Block.C (p : Block k) (X w : ℂ) : ℂ := (∑ a, p.R X w a) / (p.m : ℂ)

/-- Rotate the logarithm cut so that the path 0, -i, 1-i, 1 ends at +i. -/
def bit (w : ℂ) : ℂ :=
  exp ((log (-I * (1 - 2*w)) + I * (Real.pi : ℂ) / 2) / 2)

def B (k : ℕ) (X w : ℂ) : ℂ :=
  (1 + bit w) * ((∑ p : Block k, p.C X w) / (Fintype.card (Block k) : ℂ)) ^ k

def W (q : ℂ) (k : ℕ) : ℂ := ∏ j ∈ Ico 1 k, (1 - q^j) * (1 - (q^j)⁻¹)

def term (k : ℕ) (X q w : ℂ) : ℂ :=
  if 2 ≤ k then (d k : ℂ) * W q k * B k X w else 0

def germ (X q w : ℂ) : ℂ := 2 + q + ∑' k, term k X q w

def F (X q : ℂ) : ℂ := germ X q 1

def slit : Set ℂ := {w | ‖w‖ < 2 ∧ -I * (1 - 2*w) ∈ Complex.slitPlane}

def domain : Set (ℂ × ℂ × ℂ) := {z | ‖z.1‖ < 1 ∧ z.2.1 ≠ 0 ∧ z.2.2 ∈ slit}

def torsion : Set ℂ := {q | ∃ n : ℕ, 0 < n ∧ q^n = 1}

def primitiveMean (X : ℂ) (n : ℕ) [NeZero n] : ℂ :=
  (∑ a : (ZMod n)ˣ, F X (principal n ^ a.val.val)) / (Fintype.card (ZMod n)ˣ : ℂ)

/-- The subfield generated directly by the indicated values, not by their traces. -/
def generated (K : Type) [Field K] [Algebra K ℂ] (x : K) : IntermediateField K ℂ :=
  IntermediateField.adjoin K (F (algebraMap K ℂ x) '' torsion)

def Good {K : Type} [Field K] [NumberField K] [Algebra K ℂ] (x : K) : Prop :=
  IntermediateField.adjoin ℚ ({x} : Set K) = ⊤ ∧ ‖algebraMap K ℂ x‖ < 1 ∧
  ∀ v w : K →+* ℝ, |v x| ≤ 1 → |w x| ≤ 1 → v = w

end TorsionFields
