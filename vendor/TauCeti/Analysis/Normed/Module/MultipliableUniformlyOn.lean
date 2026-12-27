/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.Analysis.Normed.Module.MultipliableUniformlyOn. -/
module

public import Mathlib
public import TauCeti.Analysis.Normed.Ring.InfiniteProd.Basic
public import TauCeti.Topology.Algebra.InfiniteSum.UniformOn

public section

open Filter Finset Function Metric Set Topology

namespace TauCeti

section NonnegTails

variable {α ι : Type*}

/-- For nonnegative real-valued functions on `s`, `SummableUniformlyOn u s` is equivalent to
pointwise summability on `s` together with uniformly vanishing cofinite tails on `s`. -/
theorem summableUniformlyOn_iff_tail_tsum_lt {u : ι → α → ℝ} {s : Set α}
    (hu₀ : ∀ i, ∀ x ∈ s, 0 ≤ u i x) :
    SummableUniformlyOn u s ↔
      (∀ x ∈ s, Summable (u · x)) ∧
        ∀ ε > 0, ∃ t : Finset ι, ∀ x ∈ s, ∑' i : {i // i ∉ t}, u i x < ε := by
  refine ⟨fun h ↦ ⟨fun x hx ↦ h.summable hx, fun ε hε ↦ ?_⟩, fun ⟨hsum, htail⟩ ↦ ?_⟩
  · obtain ⟨t, ht⟩ := eventually_atTop.mp <|
      Metric.tendstoUniformlyOn_iff.mp h.hasSumUniformlyOn.tendstoUniformlyOn ε hε
    refine ⟨t, fun x hx ↦ ?_⟩
    have hxt := ht t Finset.Subset.rfl x hx
    have hsplit := (h.summable hx).sum_add_tsum_subtype_compl t
    have hnn : 0 ≤ ∑' i : {i // i ∉ t}, u i x :=
      tsum_nonneg fun i ↦ hu₀ i x hx
    rw [Real.dist_eq, ← hsplit, add_sub_cancel_left, abs_of_nonneg hnn] at hxt
    exact hxt
  · refine (HasSumUniformlyOn.summableUniformlyOn (g := fun x ↦ ∑' i, u i x) ?_)
    rw [hasSumUniformlyOn_iff_tendstoUniformlyOn, Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨t₀, ht₀⟩ := htail ε hε
    refine eventually_atTop.mpr ⟨t₀, fun t hsub x hx ↦ ?_⟩
    have hsplit_t := (hsum x hx).sum_add_tsum_subtype_compl t
    have hsplit_t₀ := (hsum x hx).sum_add_tsum_subtype_compl t₀
    have hle : ∑ i ∈ t₀, u i x ≤ ∑ i ∈ t, u i x :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ hu₀ i x hx
    have hnn : 0 ≤ ∑' i : {i // i ∉ t}, u i x := tsum_nonneg fun i ↦ hu₀ i x hx
    rw [Real.dist_eq, ← hsplit_t, add_sub_cancel_left, abs_of_nonneg hnn]
    linarith [ht₀ x hx]

end NonnegTails

end TauCeti

namespace SummableUniformlyOn

section Vanishing

variable {α ι E : Type*} [SeminormedAddCommGroup E]

/-- If `u : ι → α → E` is uniformly summable on `s`, then for every `ε > 0` there is a finite set
`t` such that every finite sub-sum disjoint from `t` has norm uniformly below `ε` on `s`. -/
theorem exists_finset_forall_disjoint_norm_sum_lt {u : ι → α → E} {s : Set α}
    (hu : SummableUniformlyOn u s) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : Finset ι, ∀ r : Finset ι, Disjoint r t → ∀ x ∈ s, ‖∑ i ∈ r, u i x‖ < ε := by
  simpa [Metric.mem_ball, dist_zero_right] using hu.vanishing (Metric.ball_mem_nhds 0 hε)

end Vanishing

section ArbitrarySet

variable {α ι R : Type*} [NormedCommRing R] [NormOneClass R]

/-- **Nowhere-vanishing cofinite tail product and factors.** If `∑' i, ‖f i x‖` converges uniformly
on `s`, then outside a finite set `t` both every individual factor `1 + f i x` (`i ∉ t`) and the
complementary infinite product `∏' i : {i // i ∉ t}, (1 + f i x)` are nonzero at every point of
`s`. -/
theorem exists_finset_tprod_compl_one_add_ne_zero {f : ι → α → R} {s : Set α}
    (htail : SummableUniformlyOn (fun i x ↦ ‖f i x‖) s) :
    ∃ t : Finset ι,
      (∀ i ∉ t, ∀ x ∈ s, 1 + f i x ≠ 0) ∧
        ∀ x ∈ s, (∏' i : {i // i ∉ t}, (1 + f i x)) ≠ 0 := by
  have hnn : ∀ i, ∀ x ∈ s, 0 ≤ ‖f i x‖ := fun _ _ _ ↦ norm_nonneg _
  let δ : ℝ := min (Real.log 2) (1 / 2)
  have hδ : 0 < δ := lt_min (Real.log_pos one_lt_two) one_half_pos
  obtain ⟨hsum, htail'⟩ := (TauCeti.summableUniformlyOn_iff_tail_tsum_lt hnn).mp htail
  obtain ⟨t, ht⟩ := htail' δ hδ
  refine ⟨t, fun i hi x hx hzero ↦ ?_, fun x hx hzero ↦ ?_⟩
  · have hsub : Summable fun j : {j // j ∉ t} ↦ ‖f j x‖ := (hsum x hx).subtype _
    have hle : ‖f i x‖ ≤ ∑' j : {j // j ∉ t}, ‖f j x‖ :=
      hsub.le_tsum ⟨i, hi⟩ fun _ _ ↦ norm_nonneg _
    have hlt : ‖f i x‖ < 1 :=
      hle.trans_lt ((ht x hx).trans_le ((min_le_right _ _).trans (by norm_num)))
    have h1 : (1 : ℝ) ≤ ‖1 + f i x‖ + ‖f i x‖ := by
      simpa [add_sub_cancel_right] using norm_sub_le (1 + f i x) (f i x)
    rw [hzero, norm_zero, zero_add] at h1
    linarith
  · have hsub : Summable fun j : {j // j ∉ t} ↦ ‖f j x‖ := (hsum x hx).subtype _
    have hlt : ‖(∏' j : {j // j ∉ t}, (1 + f j x)) - 1‖ < 1 := by
      calc ‖(∏' j : {j // j ∉ t}, (1 + f j x)) - 1‖
          ≤ Real.exp (∑' j : {j // j ∉ t}, ‖f j x‖) - 1 :=
            TauCeti.norm_tprod_one_add_sub_one_le hsub
        _ < Real.exp δ - 1 := sub_lt_sub_right (Real.exp_lt_exp.mpr (ht x hx)) 1
        _ ≤ Real.exp (Real.log 2) - 1 :=
            sub_le_sub_right (Real.exp_le_exp.mpr (min_le_left _ _)) 1
        _ = 1 := by rw [Real.exp_log zero_lt_two]; norm_num
    rw [hzero, zero_sub, norm_neg, norm_one] at hlt
    exact lt_irrefl 1 hlt

/-- If `∑' i, ‖f i x‖` converges uniformly on `s`, then at most finitely many factors `1 + f i`
vanish anywhere on `s`. -/
theorem finite_setOf_exists_mem_one_add_eq_zero {f : ι → α → R} {s : Set α}
    (htail : SummableUniformlyOn (fun i x ↦ ‖f i x‖) s) :
    {i : ι | ∃ x ∈ s, 1 + f i x = 0}.Finite := by
  obtain ⟨t, hfac, _⟩ := htail.exists_finset_tprod_compl_one_add_ne_zero
  refine t.finite_toSet.subset fun i ⟨x, hx, hzero⟩ ↦ ?_
  by_contra hi
  exact hfac i hi x hx hzero

/-- In a complete normed commutative ring with multiplicative norm, if `∑' i, ‖f i x‖` converges
uniformly on `s`, then at every `x ∈ s` the product `∏' i, (1 + f i x)` vanishes if and only if one
of its factors vanishes. -/
theorem tprod_one_add_eq_zero_iff [CompleteSpace R] [NormMulClass R] {f : ι → α → R} {s : Set α}
    (htail : SummableUniformlyOn (fun i x ↦ ‖f i x‖) s) {x : α} (hx : x ∈ s) :
    (∏' i, (1 + f i x)) = 0 ↔ ∃ i, 1 + f i x = 0 :=
  TauCeti.tprod_one_add_eq_zero_iff (htail.summable hx)

/-- **Uniformly bounded partial products.** If each `f i` is bounded on `s` and the norm series
`∑' i, ‖f i x‖` converges uniformly on `s`, then the finite partial products `∏ i ∈ b, (1 + f i x)`
are bounded on `s` uniformly in the finite set `b`, by some `exp C`. -/
theorem exists_forall_norm_prod_one_add_le_exp {f : ι → α → R} {s : Set α}
    (htail : SummableUniformlyOn (fun i x ↦ ‖f i x‖) s)
    (hbdd : ∀ i, ∃ M, ∀ x ∈ s, ‖f i x‖ ≤ M) :
    ∃ C : ℝ, ∀ b : Finset ι, ∀ x ∈ s, ‖∏ i ∈ b, (1 + f i x)‖ ≤ Real.exp C := by
  classical
  choose M hM using hbdd
  obtain ⟨t₀, ht₀⟩ := htail.exists_finset_forall_disjoint_norm_sum_lt zero_lt_one
  refine ⟨(∑ i ∈ t₀, max (M i) 0) + 1, fun b x hx ↦ ?_⟩
  have hsub : b ⊆ t₀ ∪ (b \ t₀) := fun i hi ↦ by by_cases h : i ∈ t₀ <;> simp [hi, h]
  have hle₁ := (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ norm_nonneg _).trans_eq
    (Finset.sum_union disjoint_sdiff_self_right (f := fun i ↦ ‖f i x‖))
  have hhead : ∑ i ∈ t₀, ‖f i x‖ ≤ ∑ i ∈ t₀, max (M i) 0 :=
    Finset.sum_le_sum fun i _ ↦ (hM i x hx).trans (le_max_left _ _)
  have htail₀ : ∑ i ∈ b \ t₀, ‖f i x‖ < 1 :=
    (Real.le_norm_self _).trans_lt (ht₀ (b \ t₀) sdiff_disjoint x hx)
  exact (b.norm_prod_one_add_le_prod_one_add_norm fun i ↦ f i x).trans <|
    (Real.prod_one_add_le_exp_sum b fun _ ↦ norm_nonneg _).trans
      (Real.exp_le_exp.mpr (by linarith))

/-- **Uniform-tail infinite-product criterion.** Let `s` be an arbitrary set (with no topology
assumed on `α`). If each `f i` is bounded on `s` and the norm series `∑' i, ‖f i x‖` converges
uniformly on `s`, then `∏' i, (1 + f i x)` converges uniformly on `s` along the unordered
finite-subset filter. -/
theorem hasProdUniformlyOn_one_add [CompleteSpace R] {f : ι → α → R} {s : Set α}
    (htail : SummableUniformlyOn (fun i x ↦ ‖f i x‖) s)
    (hbdd : ∀ i, ∃ M, ∀ x ∈ s, ‖f i x‖ ≤ M) :
    HasProdUniformlyOn (fun i x ↦ 1 + f i x) (fun x ↦ ∏' i, (1 + f i x)) s := by
  classical
  obtain ⟨C, hprod_le⟩ := htail.exists_forall_norm_prod_one_add_le_exp hbdd
  rw [hasProdUniformlyOn_iff_tendstoUniformlyOn, Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let η : ℝ := Real.log (1 + ε / (2 * Real.exp C))
  have hη : 0 < η := Real.log_pos (by linarith [div_pos hε (mul_pos zero_lt_two (Real.exp_pos C))])
  obtain ⟨t₁, ht₁⟩ := htail.exists_finset_forall_disjoint_norm_sum_lt hη
  refine eventually_atTop.mpr ⟨t₁, fun b hb x hx ↦ ?_⟩
  have hmult : Multipliable fun i ↦ 1 + f i x :=
    multipliable_one_add_of_summable (htail.summable hx)
  -- Compare `∏ i ∈ b', (1 + f i x)` against `∏ i ∈ b, (1 + f i x)` for `b ⊆ b'`, then let `b' → ∞`.
  have hle : ‖(∏' i, (1 + f i x)) - ∏ i ∈ b, (1 + f i x)‖ ≤ ε / 2 := by
    refine le_of_tendsto ((hmult.hasProd.sub_const _).norm) <|
      eventually_atTop.mpr ⟨b, fun b' hbb' ↦ ?_⟩
    have hsplit : ∏ i ∈ b', (1 + f i x) - ∏ i ∈ b, (1 + f i x) =
        (∏ i ∈ b, (1 + f i x)) * (∏ i ∈ b' \ b, (1 + f i x) - 1) := by
      conv_lhs =>
        arg 1
        rw [← Finset.union_sdiff_of_subset hbb', Finset.prod_union sdiff_disjoint.symm]
      rw [mul_sub_one]
    have hdisj : ∑ i ∈ b' \ b, ‖f i x‖ ≤ η :=
      (Real.le_norm_self _).trans (ht₁ (b' \ b) (sdiff_disjoint.mono_right hb) x hx).le
    calc ‖∏ i ∈ b', (1 + f i x) - ∏ i ∈ b, (1 + f i x)‖
        ≤ ‖∏ i ∈ b, (1 + f i x)‖ * ‖∏ i ∈ b' \ b, (1 + f i x) - 1‖ := hsplit ▸ norm_mul_le _ _
      _ ≤ Real.exp C * (Real.exp (∑ i ∈ b' \ b, ‖f i x‖) - 1) :=
          mul_le_mul (hprod_le b x hx) ((b' \ b).norm_prod_one_add_sub_one_le _)
            (norm_nonneg _) (Real.exp_nonneg C)
      _ ≤ Real.exp C * (Real.exp η - 1) :=
          mul_le_mul_of_nonneg_left (sub_le_sub_right (Real.exp_le_exp.mpr hdisj) 1)
            (Real.exp_nonneg C)
      _ = ε / 2 := by
          rw [Real.exp_log (by positivity), add_sub_cancel_left]
          have hexp : Real.exp C ≠ 0 := (Real.exp_pos C).ne'
          field_simp
  rw [dist_eq_norm]
  linarith

end ArbitrarySet

section TopologicalSpace

variable {α ι R : Type*} [TopologicalSpace α] [NormedCommRing R] [NormOneClass R] [CompleteSpace R]

/-- On a compact set `K`, continuous deviations `f i` whose norm series `∑' i, ‖f i x‖` converges
uniformly on `K` are automatically bounded termwise, so `∏' i, (1 + f i x)` converges uniformly on
`K` without any Weierstrass M-test majorant. -/
theorem hasProdUniformlyOn_one_add_of_isCompact {f : ι → α → R} {K : Set α}
    (hK : IsCompact K) (htail : SummableUniformlyOn (fun i x ↦ ‖f i x‖) K)
    (hcts : ∀ i, ContinuousOn (f i) K) :
    HasProdUniformlyOn (fun i x ↦ 1 + f i x) (fun x ↦ ∏' i, (1 + f i x)) K :=
  htail.hasProdUniformlyOn_one_add fun i ↦ hK.exists_bound_of_continuousOn (hcts i)

end TopologicalSpace

end SummableUniformlyOn

namespace TauCeti

section SequentialAndLocal

variable {α ι R : Type*} [NormedCommRing R] [NormOneClass R] [CompleteSpace R]

/-- On an open subset `U` of a locally compact space, if each `f i` is continuous on `U` and
`∑' i, ‖f i x‖` converges uniformly on every compact subset of `U`, then `∏' i, (1 + f i x)`
converges locally uniformly on `U`. -/
theorem hasProdLocallyUniformlyOn_one_add_of_forall_isCompact [TopologicalSpace α]
    [LocallyCompactSpace α] {f : ι → α → R} {U : Set α} (hU : IsOpen U)
    (htail : ∀ K ⊆ U, IsCompact K → SummableUniformlyOn (fun i x ↦ ‖f i x‖) K)
    (hcts : ∀ i, ContinuousOn (f i) U) :
    HasProdLocallyUniformlyOn (fun i x ↦ 1 + f i x) (fun x ↦ ∏' i, (1 + f i x)) U :=
  hasProdLocallyUniformlyOn_of_forall_compact hU fun K hKU hK ↦
    (htail K hKU hK).hasProdUniformlyOn_one_add_of_isCompact hK fun i ↦ (hcts i).mono hKU

end SequentialAndLocal

end TauCeti
