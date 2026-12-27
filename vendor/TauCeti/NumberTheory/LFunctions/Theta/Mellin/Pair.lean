/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.NumberTheory.LFunctions.Theta.Mellin.Pair. -/
module

public import Mathlib
public import TauCeti.Analysis.MellinTransform
public import TauCeti.NumberTheory.LFunctions.Theta.Mellin.Kernel
public import TauCeti.NumberTheory.LFunctions.Theta.Surface.Volume
public import TauCeti.NumberTheory.LSeries.FEPairWithLevel

public section

noncomputable section

open Filter MeasureTheory NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
  NumberField.Units TauCeti.NumberField.mixedEmbedding Set

open scoped Pointwise Topology nonZeroDivisors

namespace TauCeti.LFunctions

variable {K : Type*} [Field K] [NumberField K]

variable (K) in

/-- **The constant term of the Mellin kernel**, Neukirch's `a₀ = 2^(r-1) R / w` of VII (5.8),
with `r` the number of infinite places, `R` the regulator and `w` the number of roots of unity.
It is `(2^r₂ / w) vol(D)` for every unit fundamental domain `D`
(`mellinConstant_eq_mul_surfaceHaar_real`). -/
def mellinConstant : ℝ :=
  2 ^ (nrRealPlaces K + nrComplexPlaces K - 1) * regulator K / torsionOrder K

variable (K) in

theorem mellinConstant_def : mellinConstant K =
    2 ^ (nrRealPlaces K + nrComplexPlaces K - 1) * regulator K / torsionOrder K := (rfl)

variable (K) in

theorem mellinConstant_pos : 0 < mellinConstant K := by
  have := regulator_pos K
  have : (0 : ℝ) < torsionOrder K := Nat.cast_pos.mpr (torsionOrder_pos K)
  rw [mellinConstant_def]
  positivity

variable (K) in

@[simp]
theorem mellinConstant_ne_zero : mellinConstant K ≠ 0 := (mellinConstant_pos K).ne'

variable (K) in

/-- Twice Neukirch's constant term `a₀ = mellinConstant K` is `2^(r₁ + r₂) R / w`. -/
theorem two_mul_mellinConstant :
    2 * mellinConstant K =
      2 ^ (nrRealPlaces K + nrComplexPlaces K) * regulator K / torsionOrder K := by
  rw [mellinConstant_def]
  conv_rhs => rw [← Nat.sub_add_cancel (nrRealPlaces_add_nrComplexPlaces_pos K), pow_succ]
  ring

/-- Over a unit fundamental domain `D` the constant term `(2^r₂ / w) vol(D)` of the Mellin kernel
is `a₀ = 2^(r-1) R / w`, independently of `D`. -/
theorem mellinConstant_eq_mul_surfaceHaar_real {D : Set (realSpace K)}
    (hD : IsUnitFundamentalDomain K D) :
    mellinConstant K =
      2 ^ nrComplexPlaces K / torsionOrder K * (surfaceHaar K).real (Subtype.val ⁻¹' D) := by
  have := regulator_pos K
  rw [measureReal_def, surfaceHaar_of_isUnitFundamentalDomain hD,
    ENNReal.toReal_ofReal (by positivity), mellinConstant_def]
  field_simp

open scoped Classical in

/-- Over a unit fundamental domain `D` the kernel of a full lattice minus its constant term `a₀`
decays faster than every power. -/
theorem isBigO_mellinKernel_sub_mellinConstant {D : Set (realSpace K)}
    (hD : IsUnitFundamentalDomain K D) (L : Submodule ℤ (mixedSpace K)) [DiscreteTopology L]
    [IsZLattice ℝ L] (r : ℝ) :
    (fun u ↦ mellinKernel D L u - mellinConstant K) =O[atTop] (· ^ r) := by
  have h : (mellinConstant K : ℂ) = (2 : ℂ) ^ nrComplexPlaces K / (torsionOrder K : ℂ) *
      ((surfaceHaar K).real (Subtype.val ⁻¹' D) : ℂ) := by
    rw [mellinConstant_eq_mul_surfaceHaar_real hD]
    push_cast
    rfl
  simpa only [h] using isBigO_mellinKernel_sub_rpow hD.measurableSet hD.isBounded L r

open scoped Classical in

/-- Over a unit fundamental domain `D`, `mellinKernel D L - mellinConstant K` satisfies a
stretched-exponential bound with exponent `[K : ℚ]⁻¹` on every ray `[a, ∞)` with `a > 0`. -/
theorem exists_norm_mellinKernel_sub_mellinConstant_le_on_Ici {D : Set (realSpace K)}
    (hD : IsUnitFundamentalDomain K D) (L : Submodule ℤ (mixedSpace K)) [DiscreteTopology L]
    [IsZLattice ℝ L] {a : ℝ} (ha : 0 < a) :
    ∃ c > 0, ∃ C ≥ 0, ∀ u ∈ Ici a,
      ‖mellinKernel D L u - mellinConstant K‖ ≤
        C * Real.exp (-c * u ^ (Module.finrank ℚ K : ℝ)⁻¹) := by
  have hcst : (mellinConstant K : ℂ) = (2 : ℂ) ^ nrComplexPlaces K / (torsionOrder K : ℂ) *
      ((surfaceHaar K).real (Subtype.val ⁻¹' D) : ℂ) := by
    rw [mellinConstant_eq_mul_surfaceHaar_real hD]
    push_cast
    rfl
  simpa only [hcst] using
    exists_norm_mellinKernel_sub_le_on_Ici hD.measurableSet hD.isBounded L ha

open scoped Classical in

/-- **Hecke's Mellin pair of a lattice**, Neukirch VII (5.8): over a unit fundamental domain `D`,
the kernel `f_D(L, ·)` of a full lattice `L` and the kernel `f_{D⁻¹}(L^∨, ·)` of its Euclidean
dual over the inverse domain, as a functional-equation pair of level `1`, weight `1/2`, root
number `1` and constant terms `a₀ = mellinConstant K`. Both kernels are extended by zero off
`(0, ∞)`, where the pair does not read them. -/
def mellinKernelFEPair {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D)
    (L : Submodule ℤ (mixedSpace K)) [DiscreteTopology L] [IsZLattice ℝ L] :
    FEPairWithLevel ℂ where
  f := (Ioi 0).indicator (mellinKernel D L)
  g := (Ioi 0).indicator (mellinKernel D⁻¹ (mixedDual K L))
  k := 1 / 2
  ε := 1
  f₀ := mellinConstant K
  g₀ := mellinConstant K
  N := 1
  hN := one_pos
  hf_int := ((continuousOn_mellinKernel hD.measurableSet hD.isBounded L).congr
    fun _ ht ↦ indicator_of_mem ht _).locallyIntegrableOn measurableSet_Ioi
  hg_int := ((continuousOn_mellinKernel hD.inv.measurableSet hD.inv.isBounded
    (mixedDual K L)).congr fun _ ht ↦ indicator_of_mem ht _).locallyIntegrableOn measurableSet_Ioi
  hf_nonpos _ ht := indicator_of_notMem (notMem_Ioi.mpr ht) _
  hg_nonpos _ ht := indicator_of_notMem (notMem_Ioi.mpr ht) _
  hk := one_half_pos
  hε := one_ne_zero
  h_feq t ht := by
    rw [one_mul, indicator_of_mem (mem_Ioi.mpr (one_div_pos.mpr ht)), indicator_of_mem ht,
      one_div, mellinKernel_inv D L ht, ← Real.sqrt_eq_rpow, one_mul, smul_eq_mul]
  hf_top r := (isBigO_mellinKernel_sub_mellinConstant hD L r).congr'
    ((eventually_gt_atTop 0).mono fun _ ht ↦ by simp only [indicator_of_mem (mem_Ioi.mpr ht)])
    EventuallyEq.rfl
  hg_top r := (isBigO_mellinKernel_sub_mellinConstant hD.inv (mixedDual K L) r).congr'
    ((eventually_gt_atTop 0).mono fun _ ht ↦ by simp only [indicator_of_mem (mem_Ioi.mpr ht)])
    EventuallyEq.rfl

open scoped Classical in

@[simp]
theorem mellinKernelFEPair_f {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D)
    (L : Submodule ℤ (mixedSpace K)) [DiscreteTopology L] [IsZLattice ℝ L] :
    (mellinKernelFEPair hD L).f = (Ioi 0).indicator (mellinKernel D L) :=
  (rfl)

open scoped Classical in

@[simp]
theorem mellinKernelFEPair_g {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D)
    (L : Submodule ℤ (mixedSpace K)) [DiscreteTopology L] [IsZLattice ℝ L] :
    (mellinKernelFEPair hD L).g = (Ioi 0).indicator (mellinKernel D⁻¹ (mixedDual K L)) := (rfl)

open scoped Classical in

@[simp]
theorem mellinKernelFEPair_k {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D)
    (L : Submodule ℤ (mixedSpace K)) [DiscreteTopology L] [IsZLattice ℝ L] :
    (mellinKernelFEPair hD L).k = 1 / 2 := (rfl)

open scoped Classical in

@[simp]
theorem mellinKernelFEPair_ε {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D)
    (L : Submodule ℤ (mixedSpace K)) [DiscreteTopology L] [IsZLattice ℝ L] :
    (mellinKernelFEPair hD L).ε = 1 := (rfl)

open scoped Classical in

@[simp]
theorem mellinKernelFEPair_f₀ {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D)
    (L : Submodule ℤ (mixedSpace K)) [DiscreteTopology L] [IsZLattice ℝ L] :
    (mellinKernelFEPair hD L).f₀ = mellinConstant K := (rfl)

open scoped Classical in

@[simp]
theorem mellinKernelFEPair_g₀ {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D)
    (L : Submodule ℤ (mixedSpace K)) [DiscreteTopology L] [IsZLattice ℝ L] :
    (mellinKernelFEPair hD L).g₀ = mellinConstant K := (rfl)

open scoped Classical in

@[simp]
theorem mellinKernelFEPair_N {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D)
    (L : Submodule ℤ (mixedSpace K)) [DiscreteTopology L] [IsZLattice ℝ L] :
    (mellinKernelFEPair hD L).N = 1 := (rfl)

open scoped Classical in

/-- Read backwards, the pair of `L` over `D` is the pair of the Euclidean dual `L^∨` over `D⁻¹`. -/
theorem mellinKernelFEPair_symm {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D)
    (L : Submodule ℤ (mixedSpace K)) [DiscreteTopology L] [IsZLattice ℝ L] :
    (mellinKernelFEPair hD L).symm = mellinKernelFEPair hD.inv (mixedDual K L) := by
  refine FEPairWithLevel.ext (fun _ _ ↦ by simp) (fun _ _ ↦ ?_) (by simp) (by simp) (by simp)
    (by simp) (by simp)
  simp only [FEPairWithLevel.symm_g, mellinKernelFEPair_f, mellinKernelFEPair_g, inv_inv,
    mixedDual_mixedDual]

open scoped Classical in

/-- On `Re s > 1/2` the completed function of the pair is the Mellin transform of the kernel
minus its constant term, Neukirch VII (5.5). -/
theorem hasMellin_mellinKernel_sub_mellinConstant {D : Set (realSpace K)}
    (hD : IsUnitFundamentalDomain K D) (L : Submodule ℤ (mixedSpace K)) [DiscreteTopology L]
    [IsZLattice ℝ L] {s : ℂ} (hs : 1 / 2 < s.re) :
    HasMellin (fun u ↦ mellinKernel D L u - mellinConstant K) s
      ((mellinKernelFEPair hD L).Λ s) := by
  refine (hasMellin_congr fun t ht ↦ ?_).mp ((mellinKernelFEPair hD L).hasMellin hs)
  simp only [mellinKernelFEPair_f, mellinKernelFEPair_f₀, indicator_of_mem ht]

open scoped Classical in

/-- **The functional equation of the pair**, Neukirch VII (5.9) before the dual lattice is
identified: `Λ(D, L, s) = Λ(D⁻¹, L^∨, 1/2 - s)` off the poles `0` and `1/2`. -/
theorem mellinKernelFEPair_Λ_eq {D : Set (realSpace K)}
    (hD : IsUnitFundamentalDomain K D) (L : Submodule ℤ (mixedSpace K)) [DiscreteTopology L]
    [IsZLattice ℝ L] {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1 / 2) :
    (mellinKernelFEPair hD L).Λ s =
      (mellinKernelFEPair hD.inv (mixedDual K L)).Λ (1 / 2 - s) := by
  have hk : s ≠ ((mellinKernelFEPair hD L).k : ℂ) := by simpa using h1
  rw [(mellinKernelFEPair hD L).Λ_eq h0 hk, mellinKernelFEPair_symm]
  simp

open scoped Classical in

theorem mellinKernelFEPair_entireΛ_zero {D : Set (realSpace K)}
    (hD : IsUnitFundamentalDomain K D) (L : Submodule ℤ (mixedSpace K)) [DiscreteTopology L]
    [IsZLattice ℝ L] :
    (mellinKernelFEPair hD L).entireΛ 0 = (mellinConstant K : ℂ) / 2 := by
  rw [FEPairWithLevel.entireΛ_zero, mellinKernelFEPair_k, mellinKernelFEPair_f₀, smul_eq_mul]
  push_cast
  ring

open scoped Classical in

@[simp]
theorem mellinKernelFEPair_entireΛ_inv_two {D : Set (realSpace K)}
    (hD : IsUnitFundamentalDomain K D) (L : Submodule ℤ (mixedSpace K)) [DiscreteTopology L]
    [IsZLattice ℝ L] :
    (mellinKernelFEPair hD L).entireΛ 2⁻¹ = (mellinConstant K : ℂ) / 2 := by
  have hk : ((1 / 2 : ℝ) : ℂ) = (2⁻¹ : ℂ) := by norm_num
  rw [← hk, ← mellinKernelFEPair_k hD L, FEPairWithLevel.entireΛ_k, mellinKernelFEPair_k,
    mellinKernelFEPair_ε, mellinKernelFEPair_N, mellinKernelFEPair_g₀]
  simp only [Complex.ofReal_one, Complex.one_cpow, mul_one, smul_eq_mul]
  push_cast
  ring

open scoped Classical in

/-- Away from `0` and `1/2`, `entireΛ` of the lattice pair is `s * (s - 1/2) * Λ s`. -/
theorem mellinKernelFEPair_entireΛ_eq_mul_Λ {D : Set (realSpace K)}
    (hD : IsUnitFundamentalDomain K D) (L : Submodule ℤ (mixedSpace K)) [DiscreteTopology L]
    [IsZLattice ℝ L] {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1 / 2) :
    (mellinKernelFEPair hD L).entireΛ s =
      s * (s - 1 / 2) * (mellinKernelFEPair hD L).Λ s := by
  have hk : s ≠ ((mellinKernelFEPair hD L).k : ℂ) := by simpa using h1
  simpa [smul_eq_mul] using (mellinKernelFEPair hD L).entireΛ_eq_smul_Λ (.inl h0) (.inl hk)

open scoped Classical in

/-- **Critical-strip pole-cleared completion** of a lattice Mellin pair:
`4 * (mellinKernelFEPair hD L).entireΛ (s / 2)`. Away from `0` and `1` it equals
`s * (s - 1) * (mellinKernelFEPair hD L).Λ (s / 2)`, while at `0` and `1` it takes the nonzero
removable value `2 * mellinConstant K`. -/
def mellinKernelEntireCompletion {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D)
    (L : Submodule ℤ (mixedSpace K)) [DiscreteTopology L] [IsZLattice ℝ L] (s : ℂ) : ℂ :=
  4 * (mellinKernelFEPair hD L).entireΛ (s / 2)

open scoped Classical in

theorem mellinKernelEntireCompletion_def {D : Set (realSpace K)}
    (hD : IsUnitFundamentalDomain K D) (L : Submodule ℤ (mixedSpace K)) [DiscreteTopology L]
    [IsZLattice ℝ L] (s : ℂ) :
    mellinKernelEntireCompletion hD L s = 4 * (mellinKernelFEPair hD L).entireΛ (s / 2) := (rfl)

open scoped Classical in

/-- `mellinKernelEntireCompletion` is entire on `ℂ`. -/
theorem differentiable_mellinKernelEntireCompletion {D : Set (realSpace K)}
    (hD : IsUnitFundamentalDomain K D) (L : Submodule ℤ (mixedSpace K)) [DiscreteTopology L]
    [IsZLattice ℝ L] :
    Differentiable ℂ (mellinKernelEntireCompletion hD L) :=
  ((mellinKernelFEPair hD L).differentiable_entireΛ.comp
    (differentiable_id.div_const 2)).const_mul 4

open scoped Classical in

@[simp]
theorem mellinKernelEntireCompletion_zero {D : Set (realSpace K)}
    (hD : IsUnitFundamentalDomain K D) (L : Submodule ℤ (mixedSpace K)) [DiscreteTopology L]
    [IsZLattice ℝ L] :
    mellinKernelEntireCompletion hD L 0 = 2 * (mellinConstant K : ℂ) := by
  rw [mellinKernelEntireCompletion_def, zero_div, mellinKernelFEPair_entireΛ_zero]
  ring

open scoped Classical in

@[simp]
theorem mellinKernelEntireCompletion_one {D : Set (realSpace K)}
    (hD : IsUnitFundamentalDomain K D) (L : Submodule ℤ (mixedSpace K)) [DiscreteTopology L]
    [IsZLattice ℝ L] :
    mellinKernelEntireCompletion hD L 1 = 2 * (mellinConstant K : ℂ) := by
  simp [mellinKernelEntireCompletion_def]
  ring

open scoped Classical in

/-- Away from `0` and `1`, `mellinKernelEntireCompletion` equals
`s * (s - 1) * (mellinKernelFEPair hD L).Λ (s / 2)`. -/
theorem mellinKernelEntireCompletion_eq_mul_Λ {D : Set (realSpace K)}
    (hD : IsUnitFundamentalDomain K D) (L : Submodule ℤ (mixedSpace K)) [DiscreteTopology L]
    [IsZLattice ℝ L] {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    mellinKernelEntireCompletion hD L s =
      s * (s - 1) * (mellinKernelFEPair hD L).Λ (s / 2) := by
  have hs0 : s / 2 ≠ 0 := div_ne_zero h0 two_ne_zero
  have hs1 : s / 2 ≠ 1 / 2 := fun h ↦ h1 (by linear_combination 2 * h)
  rw [mellinKernelEntireCompletion_def, mellinKernelFEPair_entireΛ_eq_mul_Λ hD L hs0 hs1]
  ring

end TauCeti.LFunctions
