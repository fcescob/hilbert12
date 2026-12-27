/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, OpenAI Codex
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.Analysis.Complex.Liouville. -/
module

public import Mathlib
public import TauCeti.Algebra.GroupWithZero.Units.Basic
public import TauCeti.Analysis.Asymptotics.Lemmas
public import TauCeti.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.InnerProductSpace.Nondegenerate
public import TauCeti.Analysis.SpecialFunctions.Exp.Deriv
public import TauCeti.LinearAlgebra.Pi
public import TauCeti.MeasureTheory.Function.LocallyIntegrable
public import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

public section

open Set Filter Topology

open Complex Bornology Asymptotics

/-- The degree-zero case needed for the logarithmic derivative of the cofactor. -/
theorem Differentiable.eq_of_sublinear {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (h : f =o[cobounded ℂ] (fun z ↦ z)) (z : ℂ) : f z = f 0 := by
  have hd : Differentiable ℂ (dslope f 0) :=
    differentiableOn_univ.mp ((Complex.differentiableOn_dslope univ_mem).mpr hf.differentiableOn)
  have ht : Tendsto (dslope f 0) (cocompact ℂ) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    refine (h.sub (isLittleO_const_id_cobounded (f 0))).tendsto_div_nhds_zero.congr' ?_
    filter_upwards [eventually_ne_cobounded (0 : ℂ)] with w hw
    simp [dslope_of_ne _ hw, slope_def_field]
  have hs := sub_smul_dslope f 0 z
  rw [hd.apply_eq_of_tendsto_cocompact _ ht, smul_zero] at hs
  exact sub_eq_zero.mp hs.symm
