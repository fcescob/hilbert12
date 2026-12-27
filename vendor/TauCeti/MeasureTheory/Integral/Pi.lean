/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.MeasureTheory.Integral.Pi. -/
module

public import Mathlib
public import TauCeti.Analysis.SpecialFunctions.Pow.Real

public section

open Function MeasureTheory MeasureTheory.Measure

open scoped ENNReal NNReal

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
  [∀ i, MeasurableSpace (α i)]

/-- For a `Fin (n + 1)` family of σ-finite measures, split the lower integral of a
coordinatewise product into a lower integral over the binary product of `μ 0` and the
remaining product measure. The factors `f i` need not be measurable. -/
theorem lintegral_pi_prod_succ {n : ℕ} {α : Fin (n + 1) → Type*}
    [∀ i, MeasurableSpace (α i)] {μ : ∀ i, Measure (α i)} [∀ i, SigmaFinite (μ i)]
    {f : ∀ i, α i → ℝ≥0∞} :
    ∫⁻ x, ∏ i, f i (x i) ∂Measure.pi μ =
      ∫⁻ z, f 0 z.1 * ∏ j, f ((0 : Fin (n + 1)).succAbove j) (z.2 j)
        ∂(μ 0).prod (Measure.pi fun j => μ ((0 : Fin (n + 1)).succAbove j)) :=
  (lintegral_congr fun x : ∀ i, α i => Fin.prod_univ_succAbove (fun i => f i (x i)) 0).trans
    ((measurePreserving_piFinSuccAbove μ 0).lintegral_map_equiv
      (fun z => f 0 z.1 * ∏ j, f ((0 : Fin (n + 1)).succAbove j) (z.2 j))
      (MeasurableEquiv.piFinSuccAbove α 0)).symm

/-- Reindex a product integrand along an equivalence of finite index types. -/
theorem lintegral_pi_prod_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    {α : ι → Type*} {mα : ∀ i, MeasurableSpace (α i)} (μ : ∀ i, Measure (α i))
    [∀ i, SigmaFinite (μ i)] (e : κ ≃ ι) {f : ∀ i, α i → ℝ≥0∞} :
    ∫⁻ y, ∏ j, f (e j) (y j) ∂Measure.pi (fun j => μ (e j)) =
      ∫⁻ x, ∏ i, f i (x i) ∂Measure.pi μ := by
  rw [(measurePreserving_piCongrLeft μ e).lintegral_map_equiv _
    (MeasurableEquiv.piCongrLeft α e)]
  refine lintegral_congr fun y => ?_
  rw [← e.prod_comp fun i => f i (MeasurableEquiv.piCongrLeft α e y i)]
  exact Finset.prod_congr rfl fun j _ => by simp [MeasurableEquiv.piCongrLeft_apply_apply]

/-- The product formula for a `Fin n`-indexed product measure, by induction on `n`. -/
private theorem lintegral_fin_nat_prod_eq_prod {n : ℕ} {α : Fin n → Type*}
    {mα : ∀ i, MeasurableSpace (α i)} {μ : ∀ i, Measure (α i)} [∀ i, SigmaFinite (μ i)]
    {f : ∀ i, α i → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : ∀ i, α i, ∏ i, f i (x i) ∂Measure.pi μ = ∏ i, ∫⁻ y, f i y ∂μ i := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hprodm : Measurable fun z : ∀ j : Fin n, α ((0 : Fin (n + 1)).succAbove j) =>
          ∏ j, f ((0 : Fin (n + 1)).succAbove j) (z j) :=
        Finset.measurable_prod _ fun j _ => (hf _).comp (measurable_pi_apply j)
      calc ∫⁻ x : ∀ i, α i, ∏ i, f i (x i) ∂Measure.pi μ
          = ∫⁻ z, f 0 z.1 * ∏ j, f ((0 : Fin (n + 1)).succAbove j) (z.2 j)
              ∂(μ 0).prod (Measure.pi fun j => μ ((0 : Fin (n + 1)).succAbove j)) :=
            lintegral_pi_prod_succ
        _ = (∫⁻ y, f 0 y ∂μ 0)
              * ∫⁻ z, ∏ j, f ((0 : Fin (n + 1)).succAbove j) (z j)
                  ∂Measure.pi fun j => μ ((0 : Fin (n + 1)).succAbove j) :=
            lintegral_prod_mul (hf 0).aemeasurable hprodm.aemeasurable
        _ = (∫⁻ y, f 0 y ∂μ 0) * ∏ j, ∫⁻ y, f ((0 : Fin (n + 1)).succAbove j) y
              ∂μ ((0 : Fin (n + 1)).succAbove j) := by rw [ih fun j => hf _]
        _ = ∏ i, ∫⁻ y, f i y ∂μ i :=
            (Fin.prod_univ_succAbove (fun i => ∫⁻ y, f i y ∂μ i) 0).symm

/-- **The product formula for lower integrals over a finite product measure.** The lower integral
of `∏ i, f i (x i)` against `MeasureTheory.Measure.pi μ` is `∏ i, ∫⁻ y, f i y ∂μ i`.

This is the `ℝ≥0∞` analogue of `MeasureTheory.integral_fintype_prod_eq_prod`; unlike the Bochner
statement it needs no integrability of the factors. See
`TauCeti.lintegral_fintype_prod_eq_prod₀` for the almost everywhere measurable version, which is
obtained from this one by passing to measurable representatives. -/
theorem lintegral_fintype_prod_eq_prod {ι : Type*} [Fintype ι]
    {α : ι → Type*} {mα : ∀ i, MeasurableSpace (α i)} (μ : ∀ i, Measure (α i))
    [∀ i, SigmaFinite (μ i)] {f : ∀ i, α i → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : ∀ i, α i, ∏ i, f i (x i) ∂Measure.pi μ = ∏ i, ∫⁻ y, f i y ∂μ i := by
  let e := (Fintype.equivFin ι).symm
  rw [← lintegral_pi_prod_reindex μ e, ← e.prod_comp]
  exact lintegral_fin_nat_prod_eq_prod fun j => hf (e j)

/-- **The product formula for lower integrals over a finite product measure**, for almost
everywhere measurable factors; see `TauCeti.lintegral_fintype_prod_eq_prod` for the measurable
version. -/
theorem lintegral_fintype_prod_eq_prod₀ {ι : Type*} [Fintype ι] {α : ι → Type*}
    {mα : ∀ i, MeasurableSpace (α i)} (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)]
    {f : ∀ i, α i → ℝ≥0∞} (hf : ∀ i, AEMeasurable (f i) (μ i)) :
    ∫⁻ x : ∀ i, α i, ∏ i, f i (x i) ∂Measure.pi μ = ∏ i, ∫⁻ y, f i y ∂μ i := by
  -- Each factor may be replaced by a measurable representative: a `μ i`-null exceptional set
  -- pulls back to a `Measure.pi μ`-null one along the `i`-th coordinate.
  have hae : ∀ᵐ x : ∀ i, α i ∂Measure.pi μ, ∀ i, f i (x i) = (hf i).mk (f i) (x i) :=
    Filter.eventually_all.2 fun i => tendsto_eval_ae_ae.eventually (hf i).ae_eq_mk
  rw [lintegral_congr_ae (hae.mono fun x hx => Finset.prod_congr rfl fun i _ => hx i),
    lintegral_fintype_prod_eq_prod μ fun i => (hf i).measurable_mk]
  exact Finset.prod_congr rfl fun i _ => (lintegral_congr_ae (hf i).ae_eq_mk).symm

end TauCeti
