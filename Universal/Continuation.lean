import Universal.ValueOrbit
import Universal.Holomorphic

/-! Section 7. The same integer is assigned to equal slopes, including across
orders. Continuation means actual agreement of analytic germs along a path. -/

noncomputable section
namespace TorsionFields
open Complex Filter
open scoped Classical Topology

abbrev Label := Option (Σ k : ℕ, Σ p : Block k, (ZMod p.m)ˣ)

def slope (X : ℂ) : Label → ℂ
  | none => -2
  | some ⟨_,p,v⟩ => p.arg X v

def Active (X : ℂ) (n : ℕ) (c : ℂ) : Prop :=
  c = -2 ∨ ∃ k ≤ n, ∃ (p : Block k) (v : (ZMod p.m)ˣ), c = p.arg X v

def turn (m : ℕ) (t : ℤ) := principal m ^ t

def Winds (X : ℂ) (γ : Path (1 : ℂ) 1) (D : ℂ → ℤ) : Prop :=
  ∀ i : Label, ∃ L : C(unitInterval, ℂ), L 0 = 0 ∧
    L 1 = D (slope X i) * (2 * Real.pi * Complex.I) ∧
    ∀ t, exp (L t) = (1 + γ t * slope X i) / (1 + slope X i)

def Continues {a b : ℂ} (γ : Path a b) (f g : ℂ → ℂ) : Prop :=
  ∃ h : unitInterval → ℂ → ℂ, h 0 =ᶠ[𝓝 a] f ∧ h 1 =ᶠ[𝓝 b] g ∧
    (∀ t, AnalyticAt ℂ (h t) (γ t)) ∧ ∀ t, ∀ᶠ s in 𝓝 t, h s =ᶠ[𝓝 (γ s)] h t

variable {k : ℕ}

def Block.twist (p : Block k) (X : ℂ) (D : ℂ → ℤ) : (ZMod p.m)ˣ → ℂ :=
  fun v => turn p.m (D (p.arg X v))

def Block.moved (p : Block k) (X w : ℂ) (D : ℂ → ℤ) : ℂ :=
  (∑ a : ZMod p.m, Hilbert12.Circular.R
    (fun v => p.twist X D v * p.root X w v) a) / (p.m : ℂ)

def rolledB (k : ℕ) (X w : ℂ) (D : ℂ → ℤ) : ℂ :=
  (1 + turn 2 (D (-2)) * bit w) *
    ((∑ p : Block k, p.moved X w D) / (Fintype.card (Block k) : ℂ)) ^ k

def rolled (n : ℕ) (X q : ℂ) (D : ℂ → ℤ) (w : ℂ) : ℂ :=
  2 + q + ∑ k : Levels n, (d k.val : ℂ) * W q k.val * rolledB k.val X w D

/-- Winding equations for a given Galois action; the left sides are computed
solely from integer windings and ordinary roots of unity. -/
def Matches (X : ℂ) (n : ℕ) (σ : RingAut ℂ) (D : ℂ → ℤ) : Prop :=
  D 0 = 0 ∧ turn 2 (D (-2)) = eps σ ∧
    ∀ k ≤ n, ∀ p : Block k, Hilbert12.Circular.R (p.twist X D) 1 = p.phase X σ

def PointRule (X : ℂ) (n : ℕ) [NeZero n] (σ : RingAut ℂ) : Prop :=
  ∃ (D : ℂ → ℤ) (γ : Path (1:ℂ) 1), Matches X n σ D ∧ Winds X γ D ∧
    ∀ q : ℂ, q^n = 1 →
      let q' := q ^ (cyc n σ).val.val
      Continues γ (germ X q') (rolled n X q' D) ∧ σ (F X q) = rolled n X q' D 1

end TorsionFields
