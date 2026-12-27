/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.Analysis.Complex.CanonicalProduct.Convergence. -/
module

public import Mathlib
public import TauCeti.Algebra.GroupWithZero.Units.Basic
public import TauCeti.Analysis.Complex.CanonicalProduct.PrimaryProduct

public section

open Complex Filter Metric Topology

open scoped BigOperators

namespace Complex

variable {ι : Type*} (a : ι → ℂ) (ha : Summable (fun i ↦ ‖a i‖ ^ 2))

include ha

omit ha in

private theorem weierstrassFactor_one_mul_eq_div_inv (i : ι) (z : ℂ) :
    weierstrassFactor 1 (a i * z) = weierstrassFactor 1 (z / (a i)⁻¹) := by
  rw [div_inv_eq_mul, mul_comm]

end Complex

namespace Complex

variable {ι : Type*} (a : ι → ℂ) (m : ι → ℕ)
  (hm : Summable (fun i ↦ (m i : ℝ) * ‖a i‖ ^ 2))

include hm

private theorem summable_mul_div_pow_inv :
    ∀ R : ℝ, 0 < R → Summable fun i ↦ (m i : ℝ) * (R / ‖(a i)⁻¹‖) ^ (1 + 1) := by
  intro R _
  have heq (i : ι) : (m i : ℝ) * (R / ‖(a i)⁻¹‖) ^ (1 + 1) = R ^ 2 * ((m i : ℝ) * ‖a i‖ ^ 2) := by
    rw [norm_inv, div_inv_eq_mul, mul_pow]
    ring
  simpa only [heq] using hm.mul_left (R ^ 2)

/-- A product with natural multiplicities is entire under weighted square summability. -/
@[fun_prop]
theorem differentiable_tprod_weierstrassFactor_one_pow :
    Differentiable ℂ (fun z ↦ ∏' i, weierstrassFactor 1 (a i * z) ^ m i) := by
  simpa only [← weierstrassFactor_one_mul_eq_div_inv a] using
    differentiable_tprod_weierstrassFactor_div_pow (a := fun i ↦ (a i)⁻¹) (p := fun _ ↦ 1)
      (m := m) (summable_mul_div_pow_inv a m hm)

/-- For distinct slopes, the prescribed multiplicity is the exact order at the corresponding
root. -/
theorem analyticOrderAt_tprod_weierstrassFactor_one_pow_of_injective {z : ℂ} {i : ι}
    (ha : Function.Injective a) (hi : a i * z = 1) :
    analyticOrderAt (fun w ↦ ∏' j, weierstrassFactor 1 (a j * w) ^ m j) z = m i := by
  have hai : (a i)⁻¹ ≠ 0 := inv_ne_zero (left_ne_zero_of_mul (by rw [hi]; exact one_ne_zero))
  rw [eq_inv_of_mul_eq_one_right hi]
  simpa only [← weierstrassFactor_one_mul_eq_div_inv a] using
    analyticOrderAt_tprod_weierstrassFactor_div_pow_of_injective i (fun _ ↦ hai)
      (summable_mul_div_pow_inv a m hm) (inv_injective.comp ha)

/-- Products with natural multiplicities converge locally uniformly on the whole plane. -/
theorem hasProdLocallyUniformlyOn_weierstrassFactor_one_pow :
    HasProdLocallyUniformlyOn (fun i z ↦ weierstrassFactor 1 (a i * z) ^ m i)
      (fun z ↦ ∏' i, weierstrassFactor 1 (a i * z) ^ m i) Set.univ := by
  simpa only [← weierstrassFactor_one_mul_eq_div_inv a] using
    hasProdLocallyUniformlyOn_weierstrassFactor_div_pow (a := fun i ↦ (a i)⁻¹) (p := fun _ ↦ 1)
      (m := m) (summable_mul_div_pow_inv a m hm)

/-- The weighted product vanishes exactly at a root whose prescribed multiplicity is nonzero. -/
theorem tprod_weierstrassFactor_one_pow_eq_zero_iff (z : ℂ) :
    (∏' i, weierstrassFactor 1 (a i * z) ^ m i) = 0 ↔
      ∃ i, m i ≠ 0 ∧ a i * z = 1 := by
  simpa only [← weierstrassFactor_one_mul_eq_div_inv a,
    TauCeti.inv_ne_zero_and_inv_eq_iff_mul_eq_one] using
    tprod_weierstrassFactor_div_pow_eq_zero_iff (a := fun i ↦ (a i)⁻¹) (p := fun _ ↦ 1) (m := m)
      (summable_mul_div_pow_inv a m hm) z

end Complex
