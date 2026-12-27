/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.RingTheory.LocalRing.Card. -/
module

public import Mathlib
public import TauCeti.RingTheory.LocalRing.ResidueField.Quotient

public section

namespace TauCeti.IsLocalRing

open _root_.IsLocalRing

variable {R : Type*} [CommRing R] [IsLocalRing R]

/-- The arithmetic shared by the two counts: if a finite set of size `r = q · m` splits into a
part of size `u` and a part of size `m`, then `q · u = r · (q - 1)`. -/
private theorem mul_eq_of_add_eq {q u m r : ℕ} (hr : r = m * q) (h : u + m = r) :
    q * u = r * (q - 1) := by
  have h' : q * u + r = q * r := by rw [hr, mul_comm m q, ← mul_add, h, hr, mul_comm m q]
  rw [Nat.mul_sub_one, mul_comm r q]
  omega

variable (R) in

/-- The maximal ideal has index `q` in `R`: `#R = #𝔪 · q`, as `R ⧸ 𝔪` is the residue field
(`TauCeti.quotientEquivResidueField`). -/
theorem card_eq_card_maximalIdeal_mul_card_residueField :
    Nat.card R = Nat.card (maximalIdeal R) * Nat.card (ResidueField R) := by
  rw [Submodule.card_eq_card_quotient_mul_card (maximalIdeal R),
    Nat.card_congr (quotientEquivResidueField (maximalIdeal.isMaximal R)).toEquiv]

variable (R) [Finite R]

/-- **The units of a finite local ring**: `q · #Rˣ = #R · (q - 1)`, where `q` is the size of the
residue field. The units are the complement of the maximal ideal, which has index `q`. -/
theorem card_residueField_mul_card_units :
    Nat.card (ResidueField R) * Nat.card Rˣ =
      Nat.card R * (Nat.card (ResidueField R) - 1) := by
  refine mul_eq_of_add_eq (m := Nat.card (maximalIdeal R))
    (card_eq_card_maximalIdeal_mul_card_residueField R) ?_
  classical
  rw [Nat.card_congr (Submonoid.unitsTypeEquivIsUnitSubmonoid.toEquiv.trans
      (Equiv.subtypeEquivRight fun _ ↦ notMem_maximalIdeal.symm)), add_comm, ← Nat.card_sum,
    Nat.card_congr (Equiv.sumCompl fun x : R ↦ x ∈ maximalIdeal R)]

variable (ι : Type*) [Fintype ι]

end TauCeti.IsLocalRing
