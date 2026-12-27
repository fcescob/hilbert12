/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.Analysis.Meromorphic.FactorizedRational. -/
module

public import Mathlib

public section

namespace Function.FactorizedRational

open scoped Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {d : 𝕜 → ℤ}

/-- The value at `y` of the finitely supported product `∏ᶠ u, (· - u) ^ d u`, as a finite
product over the support of `d`. -/
theorem finprod_apply_eq_prod (hd : d.support.Finite) (y : 𝕜) :
    (∏ᶠ u, (· - u) ^ d u) y = ∏ u ∈ hd.toFinset, (y - u) ^ d u :=
  (congrFun (finprod_eq_fun hd) y).trans <|
    finprod_eq_prod_of_mulSupport_subset _ fun u hu ↦
      hd.mem_toFinset.2 fun h ↦ hu (by simp [h])

/-- **Logarithmic derivative of a factorized rational function.** If `d` has finite support,
then at a point `z` with `d z = 0` the logarithmic derivative of `∏ᶠ u, (· - u) ^ d u` is
`∑ᶠ u, d u / (z - u)`. -/
theorem logDeriv_eq_finsum (hd : d.support.Finite) {z : 𝕜} (hz : d z = 0) :
    logDeriv (∏ᶠ u, (· - u) ^ d u) z = ∑ᶠ u, (d u : 𝕜) / (z - u) := by
  classical
  have hzu (u : 𝕜) (hu : u ∈ hd.toFinset) : z - u ≠ 0 :=
    sub_ne_zero.2 fun h ↦ hd.mem_toFinset.1 hu (h ▸ hz)
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := hd.toFinset)
      (by rw [mulSupport d, hd.coe_toFinset])]
  simp only [Pi.pow_def]
  rw [logDeriv_prod (f := fun u w ↦ (w - u) ^ d u) (fun u hu ↦ zpow_ne_zero _ (hzu u hu))
      fun u hu ↦ (differentiableAt_id.sub_const u).zpow (.inl (hzu u hu)),
    finsum_eq_sum_of_support_subset (s := hd.toFinset)]
  · refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [logDeriv_fun_zpow (f := fun w ↦ w - u) (by fun_prop)]
    simp [logDeriv_apply, div_eq_mul_inv]
  · exact fun u hu ↦ hd.mem_toFinset.2 fun h ↦ hu (by simp [h])

/-- A local factorization into a factorized rational function and a differentiable nonzero
cofactor identifies the remaining logarithmic derivative, with the same integer multiplicities
as the factorization. -/
theorem logDeriv_sub_sum_eq {f g : 𝕜 → 𝕜} (hd : d.support.Finite) {z : 𝕜}
    (hdz : d z = 0) (hg : DifferentiableAt 𝕜 g z) (hg₀ : g z ≠ 0)
    (hfg : f =ᶠ[𝓝 z] (∏ᶠ u, (· - u) ^ d u) * g) :
    logDeriv f z - ∑ u ∈ hd.toFinset, (d u : 𝕜) / (z - u) = logDeriv g z := by
  rw [(logDeriv_congr_nhds hfg).eq_of_nhds,
    logDeriv_mul (f := ∏ᶠ u, (· - u) ^ d u) z (ne_zero hdz) hg₀
      (analyticAt (by simp [hdz])).differentiableAt hg,
    logDeriv_eq_finsum hd hdz,
    finsum_eq_sum_of_support_subset _ (s := hd.toFinset)
      (fun u hu ↦ hd.mem_toFinset.mpr fun hzero ↦ hu (by simp [hzero]))]
  simp

end Function.FactorizedRational
