/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.NumberTheory.NumberField.CanonicalEmbedding.IdealLattice. -/
module

public import Mathlib
public import TauCeti.Algebra.Module.ZLattice.Summable
public import TauCeti.RingTheory.Ideal.Norm.AbsNorm

public section

open MeasureTheory Module NumberField NumberField.mixedEmbedding Set

open scoped nonZeroDivisors

namespace NumberField.mixedEmbedding

variable {K : Type*} [Field K] [NumberField K]

open scoped Classical in

/-- **The covolume of the lattice of `I * 𝔞`** is `N 𝔞` times the covolume of the lattice of
`I`. -/
theorem covolume_idealLattice_mul_mk0 (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (𝔞 : (Ideal (𝓞 K))⁰) :
    ZLattice.covolume (idealLattice K (I * FractionalIdeal.mk0 K 𝔞)) =
      Ideal.absNorm (𝔞 : Ideal (𝓞 K)) * ZLattice.covolume (idealLattice K I) := by
  rw [covolume_idealLattice, covolume_idealLattice, Units.val_mul, map_mul,
    FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_absNorm]
  push_cast
  ring

/-- A nonzero point of an ideal lattice has nonzero norm: it is the image of a nonzero element of
`K`, whose norm `|N(a)|` does not vanish. -/
theorem norm_ne_zero_of_mem_idealLattice {I : (FractionalIdeal (𝓞 K)⁰ K)ˣ} {x : mixedSpace K}
    (hx : x ∈ idealLattice K I) (h0 : x ≠ 0) : mixedEmbedding.norm x ≠ 0 := by
  obtain ⟨a, -, rfl⟩ := (mem_idealLattice K I).mp hx
  exact fun h ↦ h0 ((norm_eq_zero_iff' (mem_range_self a)).mp h)

end NumberField.mixedEmbedding
