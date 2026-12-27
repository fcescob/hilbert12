/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.Analysis.Complex.CanonicalProduct.Weighted. -/
module

public import Mathlib
public import TauCeti.Analysis.Complex.CanonicalProduct.Convergence

public section

open Filter Set Topology

namespace Complex

variable {S : Set ℂ} (m : S → ℕ) (hsum : Summable (fun ρ : S ↦ (m ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2))

include hsum

open scoped Classical in

/-- The analytic order of the genus-one product over a weighted point set avoiding `0` is the
prescribed multiplicity on the set and zero off it. -/
theorem analyticOrderAt_tprod_weierstrassFactor_one_inv_mul_pow (hzero : (0 : ℂ) ∉ S) (z : ℂ) :
    analyticOrderAt (fun w ↦ ∏' ρ : S, weierstrassFactor 1 ((ρ : ℂ)⁻¹ * w) ^ m ρ) z =
      if hz : z ∈ S then (m ⟨z, hz⟩ : ℕ∞) else 0 := by
  have hsum' : Summable (fun ρ : S ↦ (m ρ : ℝ) * ‖(ρ : ℂ)⁻¹‖ ^ 2) := by
    simpa only [norm_inv, inv_pow, div_eq_mul_inv] using hsum
  split_ifs with hz
  · have hz0 : z ≠ 0 := fun h ↦ hzero (h ▸ hz)
    exact analyticOrderAt_tprod_weierstrassFactor_one_pow_of_injective _ m hsum'
      (i := ⟨z, hz⟩) (inv_injective.comp Subtype.val_injective) (inv_mul_cancel₀ hz0)
  · rw [((differentiable_tprod_weierstrassFactor_one_pow _ m hsum').analyticAt
      z).analyticOrderAt_eq_zero, ne_eq, tprod_weierstrassFactor_one_pow_eq_zero_iff _ m hsum']
    rintro ⟨ρ, -, hρ⟩
    have hρ0 : (ρ : ℂ) ≠ 0 := by
      rintro h
      simp [h] at hρ
    exact hz (((inv_mul_eq_one₀ hρ0).mp hρ) ▸ ρ.property)

open scoped Classical in

/-- The native divisor of the genus-one product over a weighted point set avoiding `0` is the
prescribed multiplicity on the set and zero off it. -/
theorem divisor_tprod_weierstrassFactor_one_inv_mul_pow (hzero : (0 : ℂ) ∉ S) (z : ℂ) :
    MeromorphicOn.divisor (fun w ↦ ∏' ρ : S, weierstrassFactor 1 ((ρ : ℂ)⁻¹ * w) ^ m ρ)
      Set.univ z = if hz : z ∈ S then (m ⟨z, hz⟩ : ℤ) else 0 := by
  have hF := differentiable_tprod_weierstrassFactor_one_pow (fun ρ : S ↦ (ρ : ℂ)⁻¹) m
    (by simpa only [norm_inv, inv_pow, div_eq_mul_inv] using hsum)
  rw [MeromorphicOn.AnalyticOnNhd.divisor_apply (fun w _ ↦ hF.analyticAt w) (Set.mem_univ z),
    analyticOrderAt_tprod_weierstrassFactor_one_inv_mul_pow m hsum hzero z]
  split_ifs <;> simp

end Complex
