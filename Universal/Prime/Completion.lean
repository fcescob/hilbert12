import Universal.Prime.Basic
import TauCeti.NumberTheory.LFunctions.DedekindZeta.Growth
import TauCeti.NumberTheory.LFunctions.DedekindZeta.Nonvanishing
import OAI.NumberTheory.ExtendedRiemannHypothesis.Main

/-! Match the independently constructed continuations by uniqueness on ℂ ∖ {1}.
The functional equation excludes zeros on the left boundary using nonvanishing
on the right; the repaired values at 0 and 1 are not zeros. -/
noncomputable section
namespace TorsionFields.PrimeEstimate
open TauCeti TauCeti.LFunctions NumberField Set Complex Filter
open scoped Topology

variable (K : Type) [Field K] [NumberField K]

def xi : ℂ → ℂ := toMeromorphicNFOn
  (fun s : ℂ => s * (s-1) * completedDedekindZeta K s) univ

lemma xi_differentiable : Differentiable ℂ (xi K) :=
  differentiable_toMeromorphicNFOn_mul_completedDedekindZeta K

lemma xi_order : OrderLE (xi K) 1 := orderLE_toMeromorphicNFOn_mul_completedDedekindZeta K

lemma xi_ne_zero {s : ℂ} (hs : 1 ≤ s.re) : xi K s ≠ 0 :=
  toMeromorphicNFOn_mul_completedDedekindZeta_ne_zero_of_one_le_re K hs

lemma xi_reflect (s : ℂ) : xi K (1-s) = xi K s := by
  unfold xi
  by_cases h0 : s = 0
  · simp [h0]
  by_cases h1 : s = 1
  · simp [h1]
  have he : 1-s ≠ 1 := fun h => h0 (by linear_combination -h)
  rw [toMeromorphicNFOn_mul_completedDedekindZeta_eq K (sub_ne_zero.mpr (Ne.symm h1)) he,
    toMeromorphicNFOn_mul_completedDedekindZeta_eq K h0 h1,completedDedekindZeta_one_sub]
  ring

lemma xi_zero : xi K 0 ≠ 0 := by
  rw [← xi_reflect, sub_zero]
  exact xi_ne_zero K (by simp)

lemma xi_three_halves : xi K (3/2) ≠ 0 := xi_ne_zero K (by norm_num)

lemma zeta_agreement {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hr : ∀ s : ℂ, 1 < s.re → g s = (s-1)*dedekindZeta K s) (s : ℂ) (hs : s ≠ 1) :
    g s = (s-1)*dedekindZetaC K s := by
  let U := ({1} : Set ℂ)ᶜ
  have ha : AnalyticOnNhd ℂ (fun z : ℂ => (z-1)*dedekindZetaC K z) U :=
    fun z hz => (analyticAt_id.sub analyticAt_const).mul (analyticAt_dedekindZetaC K hz)
  have he : g =ᶠ[𝓝 (2:ℂ)] fun z => (z-1)*dedekindZetaC K z := by
    filter_upwards [continuous_re.continuousAt.eventually
      (eventually_gt_nhds (show (1:ℝ) < (2:ℂ).re by norm_num))] with z hz
    rw [hr z hz,dedekindZetaC_eq_dedekindZeta K hz]
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (fun z _ => hg.analyticAt z) ha
    (isConnected_compl_singleton_of_one_lt_rank (by simp) 1).isPreconnected
    (show (2:ℂ) ∈ U by simp [U]) he (show s ∈ U from hs)

/-- The critical-line assertion for the actual zeros used in the explicit formula. -/
theorem xi_critical (s : ℂ) (hz : xi K s = 0) : s.re = 1/2 := by
  have hlt : s.re < 1 := re_lt_one_of_toMeromorphicNFOn_mul_completedDedekindZeta_eq_zero K hz
  have hlt' := re_lt_one_of_toMeromorphicNFOn_mul_completedDedekindZeta_eq_zero K
    ((xi_reflect K s).trans hz)
  rw [sub_re,one_re] at hlt'
  have hpos : 0 < s.re := by linarith
  have h0 := ne_zero_of_re_pos hpos
  have h1 : s ≠ 1 := by rintro rfl; simp at hlt
  unfold xi at hz
  rw [toMeromorphicNFOn_mul_completedDedekindZeta_eq K h0 h1] at hz
  have hl := (mul_eq_zero.mp hz).resolve_left (mul_ne_zero h0 (sub_ne_zero.mpr h1))
  obtain ⟨g,hg,_,hr,hc⟩ := OAI.NumberTheory.ExtendedRiemannHypothesis.dedekindZeta_criticalLine K
  apply hc s hpos hlt
  rw [zeta_agreement K hg hr s h1,dedekindZetaC_eq_mul_completedDedekindZeta K h0 h1,hl,
    mul_zero,mul_zero]

end TorsionFields.PrimeEstimate
