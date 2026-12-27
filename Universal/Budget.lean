import Universal.Slots
import Universal.Generation

/-! Section 8, including the displayed numerical cutoff. Constants are separated
from the witnesses: a target is specified by its degree and the finite modulus norm. -/

noncomputable section
namespace TorsionFields.Budget
open Module NumberField Polynomial Finset
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

/-- The arithmetic data allowed in the level test. `f` need not be primitive;
any nonzero integral equation of degree at most d gives the estimate. -/
structure Data (x : K) where
  D : ℕ
  H : ℕ
  f : Polynomial ℤ
  ρ : ℚ
  Dpos : 0 < D
  Htwo : 2 ≤ H
  HD : D ≤ H
  integral : IsIntegral ℤ ((D:K)*x)
  house : ∀ φ : K →+* ℂ, ‖φ ((D:K)*x)‖ ≤ H
  gen : IntermediateField.adjoin ℚ ({x} : Set K) = ⊤
  fne : f ≠ 0
  fdeg : f.natDegree ≤ finrank ℚ K
  root : f.eval₂ (Int.castRingHom K) x = 0
  rho : 1 < ρ
  outside : ∀ v : K →+* ℝ, 1 < |v x| → (ρ:ℝ) ≤ |v x|

def R (h : ℕ) := 2*h+2

def deltaBound (K : Type) [Field K] [NumberField K] (r : ℕ) :=
  (NumberField.discr K).natAbs ^ r * 2 ^ (finrank ℚ K * r * (r-1))

def supportBound (K : Type) [Field K] [NumberField K] (r F : ℕ) :=
  F * r.factorial * deltaBound K r ^ (2*r^2*(Nat.clog 2 (deltaBound K r) + finrank ℚ K * r))

def towerBound (K : Type) [Field K] [NumberField K] (r F : ℕ) :=
  deltaBound K r ^ r * supportBound K r F ^ (3*(finrank ℚ K * r)*r)

variable {x : K} (A : Data x)

def Data.denBound := (2*A.H) ^ (finrank ℚ K * (finrank ℚ K-1))

def Data.Istar (r : ℕ) := (2*A.H) ^ (finrank ℚ K*(finrank ℚ K-1)*r) * 2^(finrank ℚ K*r*(r-1))

def Data.Cx := finrank ℚ K * A.D^(finrank ℚ K-1) * (2*A.H)^(finrank ℚ K*(finrank ℚ K-1)/2)

def Data.Cstar (r : ℕ) := A.Cx * r * 2^(r*(r-1)/2)

def Data.Bstar (r T : ℕ) := A.Istar r * r * T

def Data.eta (r T J : ℕ) : ℝ :=
  (A.Bstar r T : ℝ) * finrank ℚ K * r * (A.H:ℝ)^(finrank ℚ K-1) / 2^(3*J/r)

def Data.shift (J : ℕ) : ℝ := ((A.ρ:ℝ)⁻¹)^(J-finrank ℚ K+1)

def Data.fmass : ℕ := ∑ i ∈ A.f.support, (A.f.coeff i).natAbs

/-- Exactly the three inequalities on J, over ordered reals with rational inputs. -/
structure Fits (A : Data x) (r T J : ℕ) : Prop where
  dim : finrank ℚ K ≤ J
  order : r ≤ J
  error : 2*(r:ℝ)*A.Cstar r*A.eta r T J + 2*A.Cstar r*A.shift J +
    ((J:ℝ)+1)*A.fmass/8^J ≤ 1/(100*(J:ℝ)^3)

/-- A controlled finite order Kummer datum before the real-sign adjustment. -/
structure Seed (K : Type) [Field K] [Algebra K ℂ] (r T : ℕ) where
  m : ℕ
  lo : 2 < m
  hi : m ≤ r
  root : (ZMod m)ˣ → ℂ
  nz : ∀ u, root u ≠ 0
  alg : ∀ u, IsIntegral ℤ (root u)
  bound : ∀ (t : RingAut ℂ) u, ‖t (root u)‖ ≤ (r:ℝ)*T
  perm : ∀ (σ : Gal(ℂ/K)) u, σ (root u ^ m) =
    root (@cyc m ⟨by omega⟩ σ.toRingEquiv * u) ^ m

variable [Algebra K ℂ] {r T J m : ℕ}

instance (s : Seed K r T) : NeZero s.m := ⟨by have := s.lo; omega⟩

/-- An integral polynomial representing an unnormalized Fourier transform of a
root table, including the nonprimitive indices. -/
structure Packet (x : K) (r T : ℕ) where
  m : ℕ
  lo : 2 ≤ m
  hi : m ≤ r
  U : Polynomial K
  integral : ∀ j, IsIntegral ℤ (U.coeff j)
  admitSigns : Scalable x m U
  bound : ∀ (φ : K →+* ℂ) (z : ℂ), z^m = 1 → ‖U.eval₂ φ z‖ ≤ m * ((r:ℝ)*T)^m
  root : (ZMod m)ˣ → ℂ
  power : ∀ u, U.eval₂ (algebraMap K ℂ) (principal m ^ u.val.val) = (m:ℂ) * root u ^ m

instance (p : Packet x r T) : NeZero p.m := ⟨by have := p.lo; omega⟩

def RawSupply (K : Type) [Field K] [Algebra K ℂ] (r T : ℕ) (χ : Gal(ℂ/K) → ℂ) : Prop :=
  ∃ (n : ℕ) (_ : n < r) (s : Fin n → Seed K r T) (b : K) (z : ℂ),
    b ≠ 0 ∧ z^2 = algebraMap K ℂ b ∧ IsIntegral ℤ z ∧
    (∀ τ : RingAut ℂ, ‖τ z‖ ≤ (r:ℝ)*T) ∧
    ∀ σ : Gal(ℂ/K), χ σ = σ z / z * ∏ j, phaseOf (s j).root σ.toRingEquiv

def Packets (x : K) (r T : ℕ) (χ : Gal(ℂ/K) → ℂ) : Prop :=
  ∃ (e : Fin 2) (n : ℕ) (_ : n ≤ r) (p : Fin n → Packet x r T), ∀ σ : Gal(ℂ/K),
    χ σ = eps σ.toRingEquiv ^ e.val * ∏ j, phaseOf (p j).root σ.toRingEquiv

/-- Only the exceptional real places require a high-degree shift. -/
def desired (x : K) (φ : K →+* ℂ) : ℂ :=
  if ComplexEmbedding.conjugate φ = φ ∧ 1 < ‖φ x‖ then 0 else 1

/-- Use a common clearing denominator `a` for algebraic integers in the x-basis.
The extra m clears the inverse Fourier denominator. -/
structure Rounded (A : Data x) {r T : ℕ} (p : Packet x r T) (J a : ℕ)
    (V : Polynomial K) : Prop where
  integral : ∀ j, IsIntegral ℤ ((2:K)^(3*J/p.m) * V.coeff j)
  near : ∀ (φ : K →+* ℂ) (t : ℂ), t^p.m = 1 →
    ‖(((a*p.m : ℕ):ℂ)^p.m / p.m) * p.U.eval₂ φ t * (V.eval₂ φ t)^p.m - desired x φ‖ ≤
      2 * (r:ℝ) * A.eta r T J

def Coords (A : Data x) {r T : ℕ} (p : Packet x r T) (J a : ℕ)
    (V : Polynomial K) (y : Fin p.m → K) : Prop :=
  (∀ i, ∃ z : K, IsIntegral ℤ z ∧ ∃ c : ℤ, (8:K)^J * y i = (a:K)*z + (c:K)) ∧
  (∀ (φ : K →+* ℂ) (t : ℂ), t^p.m = 1 →
    1 + ∑ i, φ (y i) * t^i.val =
      (((a*p.m : ℕ):ℂ)^p.m / p.m) * p.U.eval₂ φ t * (V.eval₂ φ t)^p.m) ∧
  (∀ i (φ : K →+* ℂ),
    ‖φ (y i) - (if i.val = 0 then desired x φ - 1 else 0)‖ ≤ 2 * (r:ℝ) * A.eta r T J)

/-- Numerator polynomial in X after shifting the exceptional real signs. -/
def ShortPoly (A : Data x) (r T J : ℕ) (y : K) (neg : Prop) : Prop :=
  ∃ Q : Polynomial ℤ, Q.natDegree ≤ J ∧ Q.eval₂ (Int.castRingHom K) x = (8:K)^J * y ∧
    (∑ i : Fin (J+1), ((Q.coeff i.val).natAbs:ℝ)) ≤
      (8:ℝ)^J * (A.Cx * (2*(r:ℝ)*A.eta r T J + if neg then A.shift J else 0)) +
        (if neg then ((J:ℝ)+1) * A.fmass else 0)

def lagMass (x : K) : ℝ :=
  ∑ φ : K →+* ℂ, let P := Lagrange.basis univ (fun ψ : K →+* ℂ => ψ x) φ
                  ; ∑ i ∈ P.support, ‖P.coeff i‖

def OneCoordinate (A : Data x) (m J : ℕ) : Prop :=
  ∀ v : (K →+* ℂ) → ℂ, (∀ φ, v (ComplexEmbedding.conjugate φ) = starRingEnd ℂ (v φ)) →
    ∃ c : K, IsIntegral ℤ ((2:K)^(3*J/m) * c) ∧ ∀ φ : K →+* ℂ,
      ‖φ c - v φ‖ ≤ (finrank ℚ K : ℝ) * (A.H:ℝ)^(finrank ℚ K-1) / 2^(3*J/m)

def Target (x : K) (m : ℕ) (U : Polynomial K) : Prop :=
  ∃ v : Fin m → (K →+* ℂ) → ℂ,
    (∀ i φ, v i (ComplexEmbedding.conjugate φ) = starRingEnd ℂ (v i φ)) ∧
    ∀ (φ : K →+* ℂ) (t : ℂ), t^m = 1 →
      U.eval₂ φ t * (∑ i, v i φ * t^i.val)^m = desired x φ

end TorsionFields.Budget
