import Research.Samples
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Data.Int.CardIntervalMod

/-! Frequencies use the positive interval `(0,N]`: for a prime `p` the
exceptional proportion of multiples is at most `1/p` at every cutoff. -/
noncomputable section
namespace TorsionFields.RayWave
open scoped Classical
open Finset Filter Topology

def proportion (P : ℕ → Prop) (N : ℕ) : ℝ :=
  (((Ioc 0 N).filter P).card : ℝ) / N

def HasDensity (P : ℕ → Prop) (d : ℝ) := Tendsto (proportion P) atTop (𝓝 d)

namespace Code
variable (C : Code)

def Sparse := Summable (fun i => (C.prime i : ℝ)⁻¹)

def exceptional (k n : ℕ) := ∃ i, k ≤ i ∧ C.prime i ∣ n

def tailMass (k : ℕ) := ∑' i : ℕ, (C.prime (i + k) : ℝ)⁻¹

abbrev Window (k : ℕ) := ∀ i : Fin k, ZMod (C.prime i.val ^ 2)

def law (k : ℕ) (P : C.Window k → Prop) : ℝ :=
  ((univ.filter P).card : ℝ) / Fintype.card (C.Window k)

end Code
end TorsionFields.RayWave
