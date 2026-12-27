/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.Analysis.SpecialFunctions.Pow.Complex. -/
module

public import Mathlib
public import TauCeti.Analysis.SpecialFunctions.Exp.Deriv
public import TauCeti.Analysis.SpecialFunctions.Pow.OfRealMul

public section

open Complex ComplexConjugate Filter

open scoped Topology

namespace TauCeti

/-- A principal complex power splits across a finite product of nonnegative reals:
`((∏ i ∈ s, f i : ℝ) : ℂ) ^ z = ∏ i ∈ s, (f i : ℂ) ^ z`. -/
theorem ofReal_prod_cpow {ι : Type*} (s : Finset ι) {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i)
    (z : ℂ) : ((∏ i ∈ s, f i : ℝ) : ℂ) ^ z = ∏ i ∈ s, (f i : ℂ) ^ z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, ofReal_mul,
      Complex.ofReal_mul_cpow (hf i (by simp)), ← ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-- A principal complex power of a natural power of a nonnegative real multiplies the exponents:
`((r : ℂ) ^ n) ^ s = (r : ℂ) ^ (n * s)`.  The argument of `(r : ℂ)` is `0`, so the principal branch
is not crossed. -/
theorem ofReal_pow_cpow {r : ℝ} (hr : 0 ≤ r) (n : ℕ) (s : ℂ) :
    ((r : ℂ) ^ n) ^ s = (r : ℂ) ^ (n * s) := by
  have harg : (r : ℂ).arg = 0 := arg_ofReal_of_nonneg hr
  rw [cpow_nat_mul' (by simp [harg, Real.pi_pos]) (by simp [harg, Real.pi_pos.le])]

end TauCeti

namespace Complex

/-- For a fixed complex base `w`, the exponential `y ↦ w ^ f y` is analytic at `x` whenever `f` is
analytic at `x` and either `w ≠ 0` or `f x ≠ 0`. -/
theorem _root_.AnalyticAt.const_cpow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {x : E} {w : ℂ} (hf : AnalyticAt ℂ f x) (h : w ≠ 0 ∨ f x ≠ 0) :
    AnalyticAt ℂ (fun y => w ^ f y) x := by
  rcases h with hw | hfx
  · exact ((differentiable_id.const_cpow (Or.inl hw)).analyticAt (f x)).comp hf
  · exact ((differentiableOn_id.const_cpow (Or.inr fun _ ht => ht)).analyticAt
      (isOpen_ne.mem_nhds hfx)).comp hf

end Complex

end
