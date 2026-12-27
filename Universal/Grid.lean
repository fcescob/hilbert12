import Universal.Forms

/-! Auxiliary statements for the signed approximation argument. An admissible
radicand can be complex at other embeddings, and need not be positive at real
places outside the closed unit disk. -/

noncomputable section
namespace TorsionFields
open Filter Polynomial NumberField
open scoped Classical Topology

variable {K : Type} [Field K] [NumberField K]

/-- Rapid approximation in the fixed denominator grid. -/
def Rapid (z : ℕ → ℂ) (a : ℂ) : Prop :=
  Tendsto (fun k : ℕ => (k : ℂ)^4 * (z k - a)) atTop (𝓝 0)

/-- A scaled coordinate may have a nonzero limit only at large conjugates. -/
def SmallCoord (x : K) (y : ℕ → K) : Prop :=
  ∀ φ : K →+* ℂ, ∃ a : ℂ, (‖φ x‖ ≤ 1 → a = 0) ∧ Rapid (fun k => φ (y k)) a

/-- Membership of the scaled coordinate in `ℤ + D O_K`. -/
def IntegralCoord (D : ℕ) (y : ℕ → K) : Prop :=
  ∀ k, ∃ z : K, IsIntegral ℤ z ∧ ∃ a : ℤ, (8:K)^k * y k = (D:K)*z + (a:K)

/-- Nonvanishing and compatibility at the real positions of the multiplication table. -/
def Scalable (x : K) (m : ℕ) (U : Polynomial K) : Prop :=
  ∀ (φ : K →+* ℂ) (t : ℂ), t^m = 1 → U.eval₂ φ t ≠ 0 ∧
    (‖φ x‖ ≤ 1 → ComplexEmbedding.conjugate φ = φ → starRingEnd ℂ t = t →
      0 < (U.eval₂ φ t).re)

/-- A uniform integral power basis denominator; no integrality of x is needed. -/
def Clears (x : K) (D : ℕ) : Prop :=
  0 < D ∧ ∀ z : K, IsIntegral ℤ z → ∃ Q : Polynomial ℤ,
    Q.natDegree < Module.finrank ℚ K ∧ Q.eval₂ (Int.castRingHom K) x = (D:K) * z

/-- The coefficient statement used to assemble a block. -/
def Coded (x : K) (m : ℕ) (y : ℕ → K) : Prop :=
  ∀ᶠ k in atTop, ∃ P : Polynomial ℤ, P.natDegree ≤ k ∧
    P.eval₂ (Int.castRingHom K) x = (8:K)^k * y k ∧
    ∀ i, 100 * m * (k+1) * k^3 * (P.coeff i).natAbs ≤ 8^k

/-- The archimedean target for the rounding, in the power basis in T. -/
def ReciprocalTable (x : K) (m : ℕ) (U : Polynomial K) : Prop :=
  ∃ v : Fin m → (K →+* ℂ) → ℂ,
    (∀ i φ, v i (ComplexEmbedding.conjugate φ) = starRingEnd ℂ (v i φ)) ∧
    ∀ (φ : K →+* ℂ) (t : ℂ), t^m = 1 → ‖φ x‖ ≤ 1 →
      U.eval₂ φ t * (∑ i, v i φ * t^i.val)^m = 1

/-- Polynomial adjustments before coefficient reduction modulo T^m - 1. -/
def Adjusted (x : K) (m : ℕ) (U : Polynomial K) (D : ℕ) : Prop :=
  ∃ (V : ℕ → Polynomial K) (P : ℕ → Polynomial K),
    (∀ k j, IsIntegral ℤ ((P k).coeff j)) ∧
    (∀ k, (Polynomial.C ((8:K)^k)) * (U * (V k)^m) = Polynomial.C (D:K) * P k) ∧
    ∀ (φ : K →+* ℂ) (t : ℂ), t^m = 1 → ∃ a : ℂ, (‖φ x‖ ≤ 1 → a = 0) ∧
      Rapid (fun k => U.eval₂ φ t * ((V k).eval₂ φ t)^m - 1) a

variable [Algebra K ℂ]

def Represented (x : K) (m : ℕ) (U : Polynomial K) : Prop :=
  ∀ᶠ k in atTop, ∃ (p : Block k), p.m = m ∧ ∃ V : Polynomial K,
    ∀ t : ℂ, t^m = 1 → 1 + p.eval (algebraMap K ℂ x) t =
      U.eval₂ (algebraMap K ℂ) t * (V.eval₂ (algebraMap K ℂ) t)^m

/-- One primitive-order factor before passage to the grid. -/
structure Slot (x : K) where
  m : ℕ
  lo : 2 ≤ m
  U : Polynomial K
  admissible : Scalable x m U
  r : (ZMod m)ˣ → ℂ
  pow : ∀ v, r v ^ m = U.eval₂ (algebraMap K ℂ) (principal m ^ v.val.val)

instance {x : K} (s : Slot x) : NeZero s.m := ⟨by have := s.lo; omega⟩

def Supplied (x : K) (χ : Gal(ℂ/K) → ℂ) : Prop :=
  ∃ (e : Fin 2) (n : ℕ) (s : Fin n → Slot x), ∀ σ : Gal(ℂ/K),
    χ σ = eps σ.toRingEquiv ^ e.val * ∏ j, phaseOf (s j).r σ.toRingEquiv

end TorsionFields
