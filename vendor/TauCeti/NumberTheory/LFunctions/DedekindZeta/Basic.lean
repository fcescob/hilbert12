/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.NumberTheory.LFunctions.DedekindZeta.Basic. -/
module

public import Mathlib
public import TauCeti.Algebra.GroupWithZero.Units.Basic
public import TauCeti.Analysis.Meromorphic.Continuation
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Estimates
public import TauCeti.Topology.ContinuousOn.PuncturedNhds

public section

noncomputable section

open Set

namespace TauCeti.LFunctions

variable (K : Type*) [Field K] [NumberField K]

/-- **The continued Dedekind zeta function** of a number field `K`: the canonical meromorphic
continuation from `Re s > 1` of Mathlib's `NumberField.dedekindZeta K`. It agrees with `ζ_K` on
`Re s > 1` once a continuation to the plane exists (`meromorphicContinuation_eqOn`), and is `0`
otherwise. -/
def dedekindZetaC : ℂ → ℂ :=
  meromorphicContinuation 1 (NumberField.dedekindZeta K)

/-- The defining equation of the continued Dedekind zeta function, through which the general
results on `meromorphicContinuation` apply to it. -/
theorem dedekindZetaC_def :
    dedekindZetaC K = meromorphicContinuation 1 (NumberField.dedekindZeta K) := (rfl)

end TauCeti.LFunctions
