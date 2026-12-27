/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.Analysis.Meromorphic.Continuation. -/
module

public import Mathlib
public import TauCeti.Analysis.Meromorphic.Identity

public section

open Filter Set

open scoped Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f g : ℂ → E} {σ : ℝ}

/-- Agreement on a right half-plane determines every punctured meromorphic germ. No
normal-form or continuity assumption on the representatives is needed. -/
theorem eventuallyEq_of_meromorphic_of_eqOn_halfPlane
    (hf : Meromorphic f) (hg : Meromorphic g)
    (hfg : EqOn f g {s | σ < s.re}) (z : ℂ) : f =ᶠ[𝓝[≠] z] g := by
  have hx : σ < ((σ + 1 : ℝ) : ℂ).re := by simp
  have hopen : IsOpen {s : ℂ | σ < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have heq : f =ᶠ[𝓝 (((σ + 1 : ℝ) : ℂ))] g := by
    filter_upwards [hopen.mem_nhds hx] with s hs using hfg hs
  exact hf.meromorphicOn.eventuallyEq_of_isPreconnected hg.meromorphicOn
    isPreconnected_univ (mem_univ _) (mem_univ z) (heq.filter_mono nhdsWithin_le_nhds)

/-- Meromorphic normal forms agreeing on a right half-plane are equal, including their
canonical zero values at poles. -/
theorem eq_of_meromorphicNFOn_of_eqOn_halfPlane
    (hf : MeromorphicNFOn f univ) (hg : MeromorphicNFOn g univ)
    (hfg : EqOn f g {s | σ < s.re}) : f = g := by
  exact funext fun z ↦ hf.eqOn_of_isPreconnected hg isPreconnected_univ (mem_univ 0)
    (eventuallyEq_of_meromorphic_of_eqOn_halfPlane
      (meromorphicOn_univ.mp hf.meromorphicOn)
      (meromorphicOn_univ.mp hg.meromorphicOn) hfg 0) (mem_univ z)

/-- The unique whole-plane meromorphic normal form agreeing with `f` on `σ < re s`,
or zero when no such continuation exists. Existence must be proved separately before
using its agreement with the original function. -/
noncomputable def meromorphicContinuation (σ : ℝ) (f : ℂ → E) : ℂ → E := by
  classical
  exact if h : ∃ g : ℂ → E, MeromorphicNFOn g univ ∧ EqOn g f {s | σ < s.re}
    then h.choose else 0

/-- The canonical continuation has normal form even in the failure case. -/
theorem meromorphicNFOn_meromorphicContinuation (σ : ℝ) (f : ℂ → E) :
    MeromorphicNFOn (meromorphicContinuation σ f) univ := by
  classical
  unfold meromorphicContinuation
  split_ifs with h
  · exact h.choose_spec.1
  · exact analyticOnNhd_const.meromorphicNFOn

/-- When a continuation exists, the canonical continuation agrees with the initial
function on its defining half-plane. -/
theorem meromorphicContinuation_eqOn
    (h : ∃ g : ℂ → E, MeromorphicNFOn g univ ∧ EqOn g f {s | σ < s.re}) :
    EqOn (meromorphicContinuation σ f) f {s | σ < s.re} := by
  classical
  simpa only [meromorphicContinuation, dite_eq_left h] using h.choose_spec.2

/-- A given normal-form continuation identifies the canonical choice. -/
theorem meromorphicContinuation_eq (hg : MeromorphicNFOn g univ)
    (hgf : EqOn g f {s | σ < s.re}) : meromorphicContinuation σ f = g := by
  exact eq_of_meromorphicNFOn_of_eqOn_halfPlane
    (meromorphicNFOn_meromorphicContinuation σ f) hg
    ((meromorphicContinuation_eqOn ⟨g, hg, hgf⟩).trans hgf.symm)

/-- Conversion of a whole-plane meromorphic function to normal form preserves its value
at every analytic point. -/
theorem toMeromorphicNFOn_apply_of_analyticAt (hf : Meromorphic f) {z : ℂ}
    (hz : AnalyticAt ℂ f z) : toMeromorphicNFOn f univ z = f z := by
  rw [toMeromorphicNFOn_eq_toMeromorphicNFAt hf.meromorphicOn (mem_univ z),
    toMeromorphicNFAt_eq_self.mpr hz.meromorphicNFAt]

/-- A meromorphic continuation analytic on the initial half-plane gives the canonical
continuation after conversion to normal form. This is how non-normalized analytic
presentations identify the canonical function. -/
theorem meromorphicContinuation_eq_toMeromorphicNFOn (hg : Meromorphic g)
    (hga : AnalyticOnNhd ℂ g {s | σ < s.re}) (hgf : EqOn g f {s | σ < s.re}) :
    meromorphicContinuation σ f = toMeromorphicNFOn g univ := by
  apply meromorphicContinuation_eq (meromorphicNFOn_toMeromorphicNFOn g univ)
  intro s hs
  rw [toMeromorphicNFOn_apply_of_analyticAt hg (hga s hs)]
  exact hgf hs

end TauCeti
