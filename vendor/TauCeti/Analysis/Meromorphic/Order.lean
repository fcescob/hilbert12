/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.Analysis.Meromorphic.Order. -/
module

public import Mathlib

public section

/-- An analytic function on a connected set has finite meromorphic order everywhere
on that set if it is nonzero at some point of the set. -/
theorem AnalyticOnNhd.meromorphicOrderAt_ne_top_of_exists_ne_zero
    {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {U : Set 𝕜} {f : 𝕜 → E} (hf : AnalyticOnNhd 𝕜 f U) (hU : IsConnected U)
    (h0 : ∃ z ∈ U, f z ≠ 0) {z : 𝕜} (hz : z ∈ U) : meromorphicOrderAt f z ≠ ⊤ := by
  have hfin := (hf.meromorphicOn.exists_meromorphicOrderAt_ne_top_iff_forall hU).mp
  have hex : ∃ z : U, meromorphicOrderAt f z ≠ ⊤ := by
    obtain ⟨z, hz, hzero⟩ := h0
    refine ⟨⟨z, hz⟩, ?_⟩
    rw [(hf z hz).meromorphicOrderAt_eq, (hf z hz).analyticOrderAt_eq_zero.mpr hzero]
    simp
  exact hfin hex ⟨z, hz⟩

open Filter Metric Topology

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {f : 𝕜 → E} {c : 𝕜} {R : ℝ}

/-- A meromorphic function has an exact simple pole if multiplying by the displacement from
that point gives a nonzero punctured limit. -/
theorem MeromorphicAt.meromorphicOrderAt_eq_neg_one_of_tendsto_sub_smul
    (hf : MeromorphicAt f c) {a : E} (ha : a ≠ 0)
    (hlim : Tendsto (fun z ↦ (z - c) • f z) (𝓝[≠] c) (𝓝 a)) :
    meromorphicOrderAt f c = (-1 : ℤ) := by
  have hm : MeromorphicAt (fun z : 𝕜 ↦ z - c) c := by fun_prop
  have h := (tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero (hm.smul hf)).mp
    ⟨a, ha, hlim⟩
  rw [meromorphicOrderAt_smul hm hf, meromorphicOrderAt_id_sub_const] at h
  exact (WithTop.add_left_inj (by simp : (1 : WithTop ℤ) ≠ ⊤)).mp
    (h.trans (by norm_num : (0 : WithTop ℤ) = 1 + (-1 : ℤ)))

end
