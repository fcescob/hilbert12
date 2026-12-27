/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.Analysis.Asymptotics.Lemmas. -/
module

public import Mathlib

public section

open Filter Topology

namespace Asymptotics

/-- **A bounded `(σ - a) • f(σ)` bounds `f` by `(σ - a)⁻¹`.** If `(σ - a) • f(σ) = O(1)` along a
filter `l` on a normed division ring `𝕜` on which eventually `σ ≠ a`, then `f(σ) = O((σ - a)⁻¹)`
along `l`. The boundedness holds in particular when the values of `f` lie in a seminormed group,
whose norm is continuous, and `(σ - a) • f(σ)` has a limit along `l` (`Filter.Tendsto.isBigO_one`).
The action of `𝕜` need only be a multiplicative action with `‖c • x‖ ≤ ‖c‖ * ‖x‖`, as
`norm_smul_le` gives for any bounded scalar action preserving zero (`SMulZeroClass`) on a
seminormed additive group. Typical choices of `l` are the one-sided and punctured
neighbourhoods of `a`. For `𝕜 = ℝ`, `a = 1` and `l = 𝓝[>] 1` this is how such a bound is
usually obtained for a Dedekind zeta function or an `L`-series near `s = 1`, from the limit of
`(s - 1) L(s)` along the real axis. -/
theorem isBigO_inv_sub_of_sub_smul_isBigO_one {𝕜 E : Type*} [NormedDivisionRing 𝕜] [Norm E]
    [MulAction 𝕜 E] (hb : ∀ (c : 𝕜) (x : E), ‖c • x‖ ≤ ‖c‖ * ‖x‖)
    {l : Filter 𝕜} {f : 𝕜 → E} {a : 𝕜} (hne : ∀ᶠ σ in l, σ ≠ a)
    (h : (fun σ ↦ (σ - a) • f σ) =O[l] fun _ ↦ (1 : ℝ)) :
    f =O[l] fun σ ↦ (σ - a)⁻¹ := by
  obtain ⟨C, hC⟩ := h.bound
  refine .of_bound C ?_
  filter_upwards [hne, hC] with σ hσ hCσ
  rw [norm_one, mul_one] at hCσ
  rw [← inv_smul_smul₀ (sub_ne_zero.2 hσ) (f σ), mul_comm]
  exact (hb _ _).trans (mul_le_mul_of_nonneg_left hCσ (norm_nonneg _))

/-- **A power bound survives a dilation of the variable.** If `g = O(u ^ p)` along `l`, `x > 0`,
and `t ↦ x t` tends to `l` along a filter `l'` eventually in `(0, ∞)`, then `t ↦ g (x t)` is
`O(t ^ p)` along `l'`. For instance `l = l' = atTop`, or `l = l' = 𝓝[>] 0`. -/
theorem IsBigO.comp_mul_left_rpow {R : Type*} [Norm R] {l l' : Filter ℝ} {g : ℝ → R} {p x : ℝ}
    (hg : g =O[l] fun u ↦ u ^ p) (hx : 0 < x) (hl : Tendsto (x * ·) l' l)
    (hpos : ∀ᶠ t in l', 0 < t) : (fun t ↦ g (x * t)) =O[l'] fun t ↦ t ^ p := by
  refine (hg.comp_tendsto hl).trans (IsBigO.of_bound (x ^ p) (hpos.mono fun t ht ↦ ?_))
  simp only [Function.comp_apply, Real.norm_eq_abs, Real.mul_rpow hx.le ht.le]
  rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx p)]

/-- **A power bound on a sequence passes to its step function.** If `u n = O(n ^ r)` as
`n → ∞`, then `u ⌊t⌋₊ = O(t ^ r)` as `t → ∞`, for every real exponent `r`. -/
theorem IsBigO.comp_natFloor_rpow {E : Type*} [Norm E] {u : ℕ → E} {r : ℝ}
    (hu : u =O[atTop] fun n ↦ (n : ℝ) ^ r) :
    (fun t : ℝ ↦ u ⌊t⌋₊) =O[atTop] (· ^ r) := by
  have hmax : (fun t : ℝ ↦ max t 0) =ᶠ[atTop] fun t ↦ t := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact max_eq_left ht
  have hequiv : (fun t : ℝ ↦ (⌊t⌋₊ : ℝ)) ~[atTop] fun t ↦ max t 0 :=
    isEquivalent_nat_floor.congr_right hmax.symm
  exact (hu.comp_tendsto tendsto_nat_floor_atTop).trans <|
    (hequiv.rpow fun _ ↦ le_max_right _ _).isBigO.congr' EventuallyEq.rfl
      (hmax.fun_comp fun t ↦ t ^ r)

/-- **An eventual big-O bound holds on a whole half-line once it holds on its intervals.** If
`f = O(g)` at `atTop` and `f = O(g)` uniformly on every interval `[a, b]`, then `f = O(g)`
uniformly on `[a, ∞)`. The norms need not be nonnegative. -/
theorem IsBigO.isBigO_principal_Ici_of_isBigO_principal_Icc {ι E F : Type*} [LinearOrder ι]
    [Norm E] [Norm F] {f : ι → E} {g : ι → F} {a : ι} (h : f =O[atTop] g)
    (hI : ∀ b, f =O[𝓟 (Set.Icc a b)] g) :
    f =O[𝓟 (Set.Ici a)] g := by
  -- `eventually_atTop` needs a nonempty order
  have : Nonempty ι := ⟨a⟩
  -- the bound at `atTop` holds with a constant `c` on some tail `[b, ∞)`, and the bound on
  -- `[a, b]` with a constant `c'`
  obtain ⟨c, hc⟩ := h.bound
  obtain ⟨b, hb⟩ := eventually_atTop.mp hc
  obtain ⟨c', hc'⟩ := isBigO_principal.mp (hI b)
  have h₀ (x : ι) (hx : a ≤ x) : ‖f x‖ ≤ c * ‖g x‖ ∨ ‖f x‖ ≤ c' * ‖g x‖ :=
    (le_total b x).imp (hb x) fun hxb ↦ hc' x ⟨hx, hxb⟩
  -- the norms may be negative, so the constraint `‖f x‖ ≤ C * ‖g x‖` is a lower bound on `C`
  -- where `‖g x‖ > 0` and an upper bound where `‖g x‖ < 0`. Take for `C` the supremum of the
  -- set `L` of the lower bounds `‖f x‖ / ‖g x‖` and of `min c c'`, which `max c c'` bounds.
  set L := insert (min c c') ((fun x ↦ ‖f x‖ / ‖g x‖) '' {x | a ≤ x ∧ 0 < ‖g x‖})
  have hL : BddAbove L := by
    refine ⟨max c c', ?_⟩
    rintro _ (rfl | ⟨y, ⟨hy, hgy⟩, rfl⟩)
    · exact min_le_max
    · dsimp only
      rw [div_le_iff₀ hgy]
      rcases h₀ y hy with h | h
      · exact h.trans (by gcongr; exact le_max_left _ _)
      · exact h.trans (by gcongr; exact le_max_right _ _)
  refine isBigO_principal.mpr ⟨sSup L, fun x (hx : a ≤ x) ↦ ?_⟩
  rcases lt_or_ge 0 ‖g x‖ with hgx | hgx
  · rw [← div_le_iff₀ hgx]
    exact le_csSup hL (.inr ⟨x, ⟨hx, hgx⟩, rfl⟩)
  -- where `‖g x‖ ≤ 0`, every `s ∈ L` satisfies the constraint at `x`: `min c c'` by the choice
  -- of `c` and `c'`, and a lower bound from `y` as `x` and `y` share the constant on `[a, max x y]`
  have hs : ∀ s ∈ L, ‖f x‖ ≤ s * ‖g x‖ := by
    rintro _ (rfl | ⟨y, ⟨hy, hgy⟩, rfl⟩)
    · rcases h₀ x hx with h | h
      · exact h.trans (mul_le_mul_of_nonpos_right (min_le_left _ _) hgx)
      · exact h.trans (mul_le_mul_of_nonpos_right (min_le_right _ _) hgx)
    · obtain ⟨d, hd⟩ := isBigO_principal.mp (hI (max x y))
      exact (hd x ⟨hx, le_max_left _ _⟩).trans <| mul_le_mul_of_nonpos_right
        ((div_le_iff₀ hgy).mpr (hd y ⟨hy, le_max_right _ _⟩)) hgx
  rcases hgx.lt_or_eq with hgx | hgx
  · rw [← le_div_iff_of_neg hgx]
    exact csSup_le (Set.insert_nonempty _ _) fun s hs' ↦ (le_div_iff_of_neg hgx).mpr (hs s hs')
  · simpa [hgx] using hs _ (Set.mem_insert _ _)

/-- **An eventual big-O bound holds on a whole half-line.** If `f = O(g)` at `atTop` and, on
every interval `[a, b]`, `‖g‖` is bounded below by a positive constant and `f` is bounded, then
`f = O(g)` uniformly on `[a, ∞)`. The lower bound on `‖g‖` may depend on `b`, so `‖g‖` may tend
to zero. -/
theorem IsBigO.isBigO_principal_Ici {ι E F : Type*} [LinearOrder ι] [Norm E] [Norm F]
    {f : ι → E} {g : ι → F} {a : ι} (h : f =O[atTop] g)
    (hg : ∀ b, ∃ c > 0, ∀ x ∈ Set.Icc a b, c ≤ ‖g x‖)
    (hf : ∀ b, ∃ B, ∀ x ∈ Set.Icc a b, ‖f x‖ ≤ B) :
    f =O[𝓟 (Set.Ici a)] g := by
  -- on `[a, b]`, `‖f‖ ≤ B` and `‖g‖ ≥ c`
  refine h.isBigO_principal_Ici_of_isBigO_principal_Icc fun b ↦ ?_
  obtain ⟨c, hc, hgc⟩ := hg b
  obtain ⟨B, hB⟩ := hf b
  refine isBigO_principal.mpr ⟨max B 0 / c, fun x hx ↦ ?_⟩
  calc ‖f x‖ ≤ max B 0 := (hB x hx).trans (le_max_left _ _)
    _ ≤ max B 0 / c * ‖g x‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      exact mul_le_mul_of_nonneg_left (hgc x hx) (le_max_right _ _)

/-- **An eventual big-O bound holds on a whole half-line, continuous version.** In a linear
order whose closed intervals are compact, if `f = O(g)` at `atTop`, both functions take values in
seminormed groups and are continuous on `[a, ∞)`, and `‖g‖` does not vanish there, then
`f = O(g)` uniformly on `[a, ∞)`. The majorant `‖g‖` may tend to zero, as for an exponentially
decaying majorant. -/
theorem IsBigO.isBigO_principal_Ici_of_continuousOn {ι E F : Type*} [LinearOrder ι]
    [TopologicalSpace ι] [CompactIccSpace ι] [SeminormedAddGroup E] [SeminormedAddGroup F]
    {f : ι → E} {g : ι → F} {a : ι} (h : f =O[atTop] g) (hf : ContinuousOn f (Set.Ici a))
    (hg : ContinuousOn g (Set.Ici a)) (hg0 : ∀ x ∈ Set.Ici a, ‖g x‖ ≠ 0) :
    f =O[𝓟 (Set.Ici a)] g := by
  -- on the compact `[a, b]`, the continuous positive `‖g‖` has a positive lower bound, and the
  -- continuous `f` is bounded
  exact h.isBigO_principal_Ici
    (fun b ↦ isCompact_Icc.exists_forall_le' (hg.norm.mono Set.Icc_subset_Ici_self)
      fun x hx ↦ (norm_nonneg _).lt_of_ne' (hg0 x hx.1))
    fun b ↦ isCompact_Icc.exists_bound_of_continuousOn (hf.mono Set.Icc_subset_Ici_self)

end Asymptotics
