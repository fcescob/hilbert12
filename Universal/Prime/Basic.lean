import Mathlib

/-! A direct argument for the degree-one acceleration using only the Dedekind
case of ERH. The test on the logarithmic scale is a triangle of width 2 log B
times exp(t/2)/B. Its transform has a double cancellation at −1/2. -/
noncomputable section
namespace TorsionFields.PrimeEstimate
open NumberField IsDedekindDomain Module MeasureTheory Set
open scoped Classical

/-- The arithmetic side of the explicit formula, including *all* prime powers. -/
abbrev Place (K : Type) [Field K] [NumberField K] := HeightOneSpectrum (𝓞 K)
abbrev Index (K : Type) [Field K] [NumberField K] := Place K × ℕ

variable {K : Type} [Field K] [NumberField K]

def size (i : Index K) := i.1.asIdeal.absNorm ^ (i.2+1)
def mass (i : Index K) := Real.log i.1.asIdeal.absNorm

def weight (B : ℝ) (y : ℕ) : ℝ :=
  Real.sqrt y / B * min (Real.log y) (max (2 * Real.log B - Real.log y) 0)

def primeSum (K : Type) [Field K] [NumberField K] (B : ℝ) : ℝ :=
  ∑' i : Index K, mass i * weight B (size i)

def logDisc (K : Type) [Field K] [NumberField K] := Real.log (discr K).natAbs

def zeroBudget (D d : ℝ) := D / 2 + 8/3 - 4/5 * d

def errorBudget (B D d : ℝ) := (B+1)^2 / B * zeroBudget D d + 5*d

def headTerm (B : ℝ) :=
  (B * Real.sqrt B - 1)^2 / (B * (3/2)^2) + (Real.sqrt B - 1)^2 / (B * (1/2)^2)

def Estimate (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ B : ℝ, 31 ≤ B → |primeSum K B - headTerm B| ≤ errorBudget B (logDisc K) (finrank ℚ K)

/-- The shifted ramp and the linear combination annihilating the two polar terms. -/
def ramp (n : ℕ) (t : ℝ) : ℝ :=
  Real.exp ((Real.log n - t)/2) * max (t - Real.log n) 0

def sample (B : ℝ) (f : ℝ → ℂ) : ℂ :=
  f (2*Real.log B) - 2 / (Real.sqrt B : ℂ) * f (Real.log B) + f 0 / B

def rampSum (K : Type) [Field K] [NumberField K] (t : ℝ) : ℂ :=
  ∑' i : Index K, (mass i : ℂ) * (ramp (size i) t : ℂ)

def primeSeries (K : Type) [Field K] [NumberField K] (s : ℂ) (i : Index K) :=
  (mass i : ℂ) * Complex.exp (-s * (Real.log (size i) : ℂ))

/-- Upper-half-line Laplace transform with absolute integrability. -/
def Transforms (f : ℝ → ℂ) (s v : ℂ) : Prop :=
  IntegrableOn (fun t : ℝ => Complex.exp (-s * t) * f t) (Ioi 0) ∧
  (∫ t : ℝ in Ioi 0, Complex.exp (-s * t) * f t) = v

/-- Subtract all logarithmic derivatives at the same regular point 3/2. -/
def partialFraction (z s : ℂ) : ℂ := (s-z)⁻¹ - (3/2-z)⁻¹

def base (t : ℝ) : ℂ := Complex.exp (-(t:ℂ)/2) * t

def atom (z : ℂ) (t : ℝ) : ℂ :=
  (Complex.exp (z*t) - Complex.exp (-(t:ℂ)/2)) / (z+1/2)^2 -
    base t * (2 / ((z+1/2)*(3/2-z)))

def window (B : ℝ) (z : ℂ) : ℂ :=
  (Complex.exp ((z+1/2)*(Real.log B : ℂ)) - 1)^2 / ((B:ℂ) * (z+1/2)^2)

structure Family (ι : Type) where
  loc : ι → ℂ
  mult : ι → ℕ

namespace Family
variable {ι : Type} (Z : Family ι)

def normTerm (i : ι) := (Z.mult i : ℝ) / ‖Z.loc i + 1/2‖^2

def Regular : Prop := (∀ i, (Z.loc i).re ≤ 1/2 ∧ Z.loc i ≠ -1/2) ∧ Summable Z.normTerm

def inverse (t : ℝ) := ∑' i, (Z.mult i : ℂ) * atom (Z.loc i) t
def eval (s : ℂ) := ∑' i, (Z.mult i : ℂ) * partialFraction (Z.loc i) s
def samples (B : ℝ) := ∑' i, (Z.mult i : ℂ) * window B (Z.loc i)

end Family

def gammaFam (a : ℕ) : Family ℕ := ⟨fun j => -((a:ℂ)*j), fun _ => 1⟩

/-- The complete partial fraction identity required from the zeta function.
`Z` consists of the actual zeros of the pole-cleared completion, with multiplicity. -/
structure ZetaData (K : Type) [Field K] [NumberField K] (ι : Type) where
  zeros : Family ι
  critical : ∀ i, (zeros.loc i).re = 1/2
  summable : Summable zeros.normTerm
  bound : ∑' i, zeros.normTerm i ≤ zeroBudget (logDisc K) (finrank ℚ K)
  const : ℂ
  identity : ∀ s : ℂ, s.re = 2 → HasSum (primeSeries K s)
    (const + partialFraction 0 s + partialFraction 1 s - zeros.eval s -
      (NumberField.InfinitePlace.nrRealPlaces K : ℂ) * (gammaFam 2).eval s -
      (NumberField.InfinitePlace.nrComplexPlaces K : ℂ) * (gammaFam 1).eval s)

end TorsionFields.PrimeEstimate
