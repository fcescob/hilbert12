/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.Analysis.Complex.InfiniteProd. -/
module

public import Mathlib
public import TauCeti.Analysis.Analytic.Order
public import TauCeti.Analysis.Meromorphic.Divisor
public import TauCeti.Analysis.Normed.Module.MultipliableUniformlyOn

public section

open Complex Filter Finset Function Metric Set Topology

open scoped BigOperators

namespace TauCeti

section GeneralIndex

variable {ι : Type*} {u : ι → ℂ → ℂ} {Ω V K : Set ℂ}

/-- Under compact-uniform norm summability on an open set `Ω ⊆ ℂ`, the infinite product
`z ↦ ∏' i, (1 + u i z)` of holomorphic factors is holomorphic on `Ω`. -/
theorem differentiableOn_tprod_one_add (hΩ : IsOpen Ω)
    (hd : ∀ i, DifferentiableOn ℂ (u i) Ω)
    (htail : ∀ K ⊆ Ω, IsCompact K → SummableUniformlyOn (fun i z ↦ ‖u i z‖) K) :
    DifferentiableOn ℂ (fun z ↦ ∏' i, (1 + u i z)) Ω :=
  (hasProdLocallyUniformlyOn_one_add_of_forall_isCompact hΩ htail
    fun i ↦ (hd i).continuousOn).differentiableOn (.of_forall fun _ ↦ by fun_prop) hΩ

/-- Under compact-uniform norm summability on an open set `Ω ⊆ ℂ`, the infinite product
`z ↦ ∏' i, (1 + u i z)` is analytic on a neighborhood of every point of `Ω`. -/
theorem analyticOnNhd_tprod_one_add (hΩ : IsOpen Ω)
    (hd : ∀ i, DifferentiableOn ℂ (u i) Ω)
    (htail : ∀ K ⊆ Ω, IsCompact K → SummableUniformlyOn (fun i z ↦ ‖u i z‖) K) :
    AnalyticOnNhd ℂ (fun z ↦ ∏' i, (1 + u i z)) Ω :=
  (differentiableOn_tprod_one_add hΩ hd htail).analyticOnNhd hΩ

/-- **Holomorphic head times zero-free tail factorization.** For every compact subset `K ⊆ Ω`,
there is a finite index set `t : Finset ι` such that the complementary infinite product
`w ↦ ∏' i : {i // i ∉ t}, (1 + u i w)` is analytic on all of `Ω`, neither it nor any factor
`1 + u i` (`i ∉ t`) vanishes on `K`, and on `Ω` the full product factors as the finite product over
`t` times this analytic tail. -/
theorem exists_finset_tprod_one_add_eq_prod_mul_compl (hΩ : IsOpen Ω)
    (hd : ∀ i, DifferentiableOn ℂ (u i) Ω)
    (htail : ∀ K ⊆ Ω, IsCompact K → SummableUniformlyOn (fun i z ↦ ‖u i z‖) K)
    (hKΩ : K ⊆ Ω) (hK : IsCompact K) :
    ∃ t : Finset ι,
      AnalyticOnNhd ℂ (fun w ↦ ∏' i : {i // i ∉ t}, (1 + u i w)) Ω ∧
        (∀ i ∉ t, ∀ w ∈ K, 1 + u i w ≠ 0) ∧
        (∀ w ∈ K, (∏' i : {i // i ∉ t}, (1 + u i w)) ≠ 0) ∧
        ∀ w ∈ Ω, ∏' i, (1 + u i w) =
          (∏ i ∈ t, (1 + u i w)) * ∏' i : {i // i ∉ t}, (1 + u i w) := by
  obtain ⟨t, hfac, hprod⟩ := (htail K hKΩ hK).exists_finset_tprod_compl_one_add_ne_zero
  have htail_compl :
      ∀ L ⊆ Ω, IsCompact L → SummableUniformlyOn (fun (i : {i // i ∉ t}) z ↦ ‖u i z‖) L :=
    fun L hLΩ hL ↦ Summable.subtype (htail L hLΩ hL) (· ∉ t)
  refine ⟨t, analyticOnNhd_tprod_one_add hΩ (fun i ↦ hd i) htail_compl, hfac, hprod, fun w hw ↦ ?_⟩
  exact (prod_mul_tprod_compl_one_add
    ((htail {w} (singleton_subset_iff.mpr hw) isCompact_singleton).summable (mem_singleton w))
    t).symm

/-- **Additivity of `analyticOrderAt` for holomorphic infinite products.** At every point `z ∈ Ω`,
the `ℕ∞`-valued analytic order of `w ↦ ∏' i, (1 + u i w)` at `z` equals the infinite sum of the
analytic orders of its factors, unconditionally (including `⊤` when some factor vanishes on a
neighborhood of `z`). -/
theorem analyticOrderAt_tprod_one_add (hΩ : IsOpen Ω)
    (hd : ∀ i, DifferentiableOn ℂ (u i) Ω)
    (htail : ∀ K ⊆ Ω, IsCompact K → SummableUniformlyOn (fun i z ↦ ‖u i z‖) K)
    {z : ℂ} (hz : z ∈ Ω) :
    analyticOrderAt (fun w ↦ ∏' i, (1 + u i w)) z =
      ∑' i, analyticOrderAt (fun w ↦ 1 + u i w) z := by
  obtain ⟨t, hana_compl, hfac, hprod, hsplit⟩ :=
    exists_finset_tprod_one_add_eq_prod_mul_compl hΩ hd htail
      (singleton_subset_iff.mpr hz) isCompact_singleton
  have heq : (fun w ↦ ∏' i, (1 + u i w)) =ᶠ[𝓝 z]
      ((∏ i ∈ t, fun w ↦ 1 + u i w) * fun w ↦ ∏' i : {i // i ∉ t}, (1 + u i w)) := by
    filter_upwards [hΩ.mem_nhds hz] with w hw
    simp [Finset.prod_apply, hsplit w hw]
  have hfac_ana (i : ι) : AnalyticAt ℂ (fun w ↦ 1 + u i w) z :=
    analyticAt_const.add ((hd i).analyticOnNhd hΩ z hz)
  have hhead_ana : AnalyticAt ℂ (∏ i ∈ t, fun w ↦ 1 + u i w) z :=
    Finset.analyticAt_prod _ fun i _ ↦ hfac_ana i
  have htail_ana : AnalyticAt ℂ (fun w ↦ ∏' i : {i // i ∉ t}, (1 + u i w)) z := hana_compl z hz
  have htail_ord : analyticOrderAt (fun w ↦ ∏' i : {i // i ∉ t}, (1 + u i w)) z = 0 :=
    htail_ana.analyticOrderAt_eq_zero.mpr (hprod z (mem_singleton z))
  have hfac_ord : ∀ i ∉ t, analyticOrderAt (fun w ↦ 1 + u i w) z = 0 := fun i hi ↦
    (hfac_ana i).analyticOrderAt_eq_zero.mpr (hfac i hi z (mem_singleton z))
  rw [analyticOrderAt_congr heq, analyticOrderAt_mul hhead_ana htail_ana, htail_ord, add_zero,
    analyticOrderAt_prod fun i _ ↦ hfac_ana i, tsum_eq_sum hfac_ord]

end GeneralIndex

end TauCeti
