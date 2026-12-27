/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.NumberTheory.NumberField.DedekindZeta. -/
module

public import Mathlib
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Restrict
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.ThreeFourOne
public import TauCeti.NumberTheory.LSeries.SumCoeff
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Count.Asymptotic

public section

open Asymptotics Filter IsDedekindDomain NumberField TauCeti.GlobalNumberFields

open scoped nonZeroDivisors Topology

namespace TauCeti

/-- The closed half-plane `Re s ≥ 1` lies in the half-plane of the Dedekind zeta continuation. -/
theorem setOf_one_le_re_subset_setOf_one_sub_one_div_finrank_lt_re
    (K : Type*) [Field K] [NumberField K] :
    {s : ℂ | 1 ≤ s.re} ⊆ {s : ℂ | 1 - 1 / (Module.finrank ℚ K : ℝ) < s.re} :=
  fun _ hs ↦
    (sub_lt_self (1 : ℝ) (one_div_pos.mpr (Nat.cast_pos.mpr Module.finrank_pos))).trans_le hs

variable (K : Type*) [Field K] [NumberField K]

private theorem card_idealsLE_eq_sum_rayClassIdealCountingFunction
    [Fintype (RayClassGroup (Modulus.one K))] (x : ℝ) :
    (idealsLE K x).card =
      ∑ c : RayClassGroup (Modulus.one K), rayClassIdealCountingFunction (Modulus.one K) c x := by
  rw [sum_rayClassIdealCountingFunction, ← Nat.card_eq_finsetCard]
  -- An ideal is prime to the trivial modulus exactly when it is nonzero.
  have hmem (I : Ideal (𝓞 K)) :
      I ∈ (Ideal (𝓞 K))⁰ ↔ I ∈ integralIdealsPrimeTo (Modulus.one K) := by
    simp [mem_nonZeroDivisors_iff_ne_zero, NumberFieldArithmetic.mem_integralIdealsAway_iff]
  exact Nat.card_congr <| Equiv.subtypeEquiv (Equiv.subtypeEquivRight hmem) fun _ ↦ mem_normLE _

/-- **The ideal count with a power saving.** The number of nonzero integral ideals of `𝓞 K` of
absolute norm at most `x` is `dedekindZeta_residue K * x + O(x ^ (1 - 1 / [K : ℚ]))`. -/
theorem isBigO_card_idealsLE_sub :
    (fun x : ℝ ↦ ((idealsLE K x).card : ℝ) - dedekindZeta_residue K * x) =O[atTop]
      fun x : ℝ ↦ x ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹) := by
  have : Fintype (RayClassGroup (Modulus.one K)) := Fintype.ofFinite _
  -- Each of the `#Cl(K)` classes of the trivial modulus has main term `ρ / #Cl(K)`.
  have hmain : ∑ _c : RayClassGroup (Modulus.one K), rayClassIdealMainTerm (Modulus.one K) =
      dedekindZeta_residue K := by
    rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul,
      rayClassIdealMainTerm_eq, Modulus.support_one, Finset.prod_empty, mul_one,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  have heq (x : ℝ) : ((idealsLE K x).card : ℝ) - dedekindZeta_residue K * x =
      ∑ c : RayClassGroup (Modulus.one K),
        ((rayClassIdealCountingFunction (Modulus.one K) c x : ℝ) -
          rayClassIdealMainTerm (Modulus.one K) * x) := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hmain,
      card_idealsLE_eq_sum_rayClassIdealCountingFunction, Nat.cast_sum]
  simp_rw [heq]
  exact IsBigO.fun_sum fun c _ ↦ isBigO_rayClassIdealCountingFunction_sub (Modulus.one K) c

private theorem isBigO_sum_Icc_dedekindZetaCoeff_sub :
    (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, (dedekindZetaCoeff K k : ℂ) -
        (dedekindZeta_residue K : ℂ) * n) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (1 - 1 / (Module.finrank ℚ K : ℝ)) := by
  -- The partial sums of the coefficients of `ζ_K` count the ideals of norm at most `n`.
  have hcount (n : ℕ) : ∑ k ∈ Finset.Icc 1 n, (dedekindZetaCoeff K k : ℂ) =
      ((idealsLE K n).card : ℂ) := by
    rw [card_idealsLE_eq_sum_Icc_dedekindZetaCoeff, Nat.floor_natCast, Nat.cast_sum]
  have hsum (n : ℕ) : ∑ k ∈ Finset.Icc 1 n, (dedekindZetaCoeff K k : ℂ) -
      (dedekindZeta_residue K : ℂ) * n =
      (((idealsLE K n).card : ℝ) - dedekindZeta_residue K * n : ℝ) := by
    simp [hcount]
  simp_rw [hsum, one_div]
  exact Complex.isBigO_ofReal_left.mpr
    ((isBigO_card_idealsLE_sub K).comp_tendsto tendsto_natCast_atTop_atTop)

/-- **The Dedekind zeta function across `Re s = 1`.** There is a function holomorphic on the
half-plane `Re s > 1 - 1 / [K : ℚ]` that agrees with `ζ_K(s) - ρ / (s - 1)` on `Re s > 1`, where
`ρ = dedekindZeta_residue K`. So `ζ_K` continues meromorphically to `Re s > 1 - 1 / [K : ℚ]`, with a
single pole, simple with residue `ρ`, at `s = 1`. -/
theorem exists_differentiableOn_eq_dedekindZeta_sub : ∃ G : ℂ → ℂ,
    DifferentiableOn ℂ G {s | 1 - 1 / (Module.finrank ℚ K : ℝ) < s.re} ∧
      ∀ s : ℂ, 1 < s.re → G s = dedekindZeta K s - dedekindZeta_residue K / (s - 1) := by
  obtain ⟨G, hG, hGζ⟩ := TauCeti.LSeries.exists_differentiableOn_eq_LSeries_sub_div_of_isBigO _ _
    (isBigO_sum_Icc_dedekindZetaCoeff_sub K)
    fun s hs ↦ (LSeriesSummable_dedekindZetaCoeff_iff K).mpr hs
  exact ⟨G, hG, fun s hs ↦ by rw [hGζ s hs, dedekindZeta_eq_LSeries_dedekindZetaCoeff]⟩

variable {K} in

/-- **The Dedekind zeta function has no zeros on the line `Re s = 1` away from its pole.** If `f`
agrees with `ζ_K` on `Re s > 1` and is complex differentiable at a point `s ≠ 1` with `Re s = 1`,
then `f s ≠ 0`. By `exists_differentiableOn_eq_dedekindZeta_sub`, such an `f` exists: the
meromorphic continuation of `ζ_K`. -/
theorem ne_zero_of_eqOn_dedekindZeta {f : ℂ → ℂ} {s : ℂ} (hs : s.re = 1) (hs1 : s ≠ 1)
    (hf : DifferentiableAt ℂ f s) (hfζ : Set.EqOn f (dedekindZeta K) {z | 1 < z.re}) :
    f s ≠ 0 := by
  obtain ⟨G, hG, hGζ⟩ := exists_differentiableOn_eq_dedekindZeta_sub K
  -- `ζ_K` continues to `T = G + ρ / (s - 1)`, which is continuous at `2s - 1 ≠ 1`.
  set T : ℂ → ℂ := fun z ↦ G z + dedekindZeta_residue K / (z - 1)
  have hs₂1 : 2 * s - 1 ≠ 1 := fun h ↦ hs1 (by linear_combination h / 2)
  have hT : ContinuousAt T (2 * s - 1) := by
    have hmem : {z : ℂ | 1 - 1 / (Module.finrank ℚ K : ℝ) < z.re} ∈ 𝓝 (2 * s - 1) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (setOf_one_le_re_subset_setOf_one_sub_one_div_finrank_lt_re K
          (show 1 ≤ (2 * s - 1).re by norm_num [hs]))
    exact (hG.differentiableAt hmem).continuousAt.add
      (continuousAt_const.div (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr hs₂1))
  have hTζ : Set.EqOn T (dedekindZeta K) {z | 1 < z.re} := fun z hz ↦ by
    simp only [T, hGζ z hz, sub_add_cancel]
  -- `ζ_K` is the `L`-series of the trivial unitary weight, whose pointwise square is itself; so
  -- the `3-4-1` criterion for unitary weights applies, with `T` continuing the square's series.
  have hζ : LSeries (normCoeff K (1 : UnitaryIdealWeight K).toIdealArithmeticFunction) =
      dedekindZeta K := by
    funext z
    rw [UnitaryIdealWeight.toIdealArithmeticFunction_one, dedekindZeta_eq_LSeries_normCoeff_one]
  exact (1 : UnitaryIdealWeight K).ne_zero_of_eqOn_LSeries hs hf (by rwa [hζ]) hT
    (by rwa [one_pow, hζ])

end TauCeti
