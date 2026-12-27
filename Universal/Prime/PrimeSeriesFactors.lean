module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Zeta.Trivial
import OAI.NumberTheory.Transcendence.Arith.Thesis.LTheory
import all OAI.NumberTheory.Transcendence.Arith.Prime.PrimeIdeal

noncomputable section
namespace TorsionFields.PrimeEstimate
open NumberField IsDedekindDomain Filter
open scoped Topology
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Arith.Prime.PIT.Analytic

/-- The denominator of the local Dedekind zeta factor. -/
@[expose] public def eulerDenom {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (s : ℂ) : ℂ :=
  1 - Complex.exp (-s * (Real.log v.asIdeal.absNorm : ℂ))

public theorem hasSum_factors (K : Type) [Field K] [NumberField K] {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun v : HeightOneSpectrum (𝓞 K) => logDeriv (eulerDenom v) s)
      (-logDeriv (dedekindZeta K) s) := by
  let : Thesis.LTheory.{0} := Thesis.assemblyStepLTheory
  have he : L K =ᶠ[𝓝 s] dedekindZeta K := by
    filter_upwards [Complex.continuous_re.continuousAt.eventually_const_lt hs] with z hz
    exact trivialL_eq_dedekindZeta K hz
  have hd : DifferentiableAt ℂ (L K) s :=
    ((1 : CFT.Hecke K).L_analyticAt ∅ (s := s) (fun _ h => by simp [h] at hs)).differentiableAt
  have hi : logDeriv (L K)⁻¹ s = -logDeriv (L K) s := by
    simpa using! logDeriv_fun_zpow hd (-1)
  rw [← (logDeriv_congr_nhds he).eq_of_nhds, ← hi]
  exact logDerivative K hs

end TorsionFields.PrimeEstimate
