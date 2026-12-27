/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.RingTheory.Ideal.Quotient.Totient. -/
module

public import Mathlib
public import TauCeti.RingTheory.LocalRing.Card

public section

namespace Ideal

variable {R : Type*} [CommRing R]

/-- For a maximal ideal `P` and `e ≠ 0`, the quotient `R ⧸ P ^ e` is a local ring: its nonunits
are the residues of the elements of `P`, which are closed under addition. -/
theorem isLocalRing_quotient_pow (P : Ideal R) [P.IsMaximal] {e : ℕ} (he : e ≠ 0) :
    IsLocalRing (R ⧸ P ^ e) := by
  have : Nontrivial (R ⧸ P ^ e) := Ideal.Quotient.nontrivial_iff.mpr
    (ne_top_of_le_ne_top (IsMaximal.ne_top inferInstance) (pow_le_self (I := P) he))
  refine .of_nonunits_add fun a b ha hb ↦ ?_
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  simp only [mem_nonunits_iff, ← map_add, Ideal.Quotient.isUnit_mk_pow_iff_notMem P he,
    not_not] at ha hb ⊢
  exact add_mem ha hb

/-- For a maximal ideal `P`, the residue field of the local ring `R ⧸ P ^ e` is `R ⧸ P`, so it
has `#(R ⧸ P)` elements. Here `e ≠ 0`, as `R ⧸ P ^ 0` is the zero ring. -/
theorem card_residueField_quotient_pow (P : Ideal R) [P.IsMaximal] {e : ℕ}
    [IsLocalRing (R ⧸ P ^ e)] :
    Nat.card (IsLocalRing.ResidueField (R ⧸ P ^ e)) = Nat.card (R ⧸ P) := by
  have he : e ≠ 0 := by
    rintro rfl
    exact (Ideal.Quotient.nontrivial_iff (I := P ^ 0)).mp inferInstance (by simp)
  let := Quotient.field P
  exact Nat.card_congr (TauCeti.residueFieldAlgEquivOfSurjective
    (ψ := (Ideal.Quotient.factor (pow_le_self he)).toIntAlgHom)
    (Quotient.factor_surjective (pow_le_self he))).toEquiv

/-- **Units of the quotient by a prime power.** For a maximal ideal `P` of a commutative ring and
`e ≠ 0`, `#(R ⧸ P ^ e)ˣ · #(R ⧸ P) = #(R ⧸ P ^ e) · (#(R ⧸ P) - 1)`, where `#` is `Nat.card`,
which is `0` on infinite types. The units of the local ring `R ⧸ P ^ e` are the residues outside
`P`, so when `R ⧸ P ^ e` is finite they make up `1 - 1 / #(R ⧸ P)` of the quotient. When
`R ⧸ P ^ e` is infinite both sides are `0`. -/
theorem card_units_quotient_pow_mul_card_quotient (P : Ideal R) [P.IsMaximal] {e : ℕ}
    (he : e ≠ 0) :
    Nat.card (R ⧸ P ^ e)ˣ * Nat.card (R ⧸ P) =
      Nat.card (R ⧸ P ^ e) * (Nat.card (R ⧸ P) - 1) := by
  classical
  let f : R ⧸ P ^ e →+* R ⧸ P := Ideal.Quotient.factor (Ideal.pow_le_self he)
  have hunit (x : R ⧸ P ^ e) : IsUnit x ↔ ¬ f x = 0 := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.isUnit_mk_pow_iff_notMem P he]
    simp [f, Ideal.Quotient.eq_zero_iff_mem]
  have hA : Nat.card (R ⧸ P ^ e) = Nat.card (R ⧸ P) * Nat.card f.toAddMonoidHom.ker := by
    rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.toAddMonoidHom.ker,
      Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f.toAddMonoidHom
        (Ideal.Quotient.factor_surjective (pow_le_self he))).toEquiv]
  obtain hfin | hinf := finite_or_infinite (R ⧸ P ^ e)
  · -- `R ⧸ P ^ e` is a finite local ring with residue field `R ⧸ P`, and its units are counted
    -- by the general local-ring count.
    have := isLocalRing_quotient_pow P he
    rw [mul_comm, ← card_residueField_quotient_pow P (e := e)]
    exact TauCeti.IsLocalRing.card_residueField_mul_card_units _
  -- If `R ⧸ P ^ e` is infinite, then so is `R ⧸ P` or the kernel `P / P ^ e`, and in the latter
  -- case `x ↦ 1 + x` embeds the kernel into the units.
  rw [Nat.card_eq_zero_of_infinite (α := R ⧸ P ^ e), zero_mul, mul_eq_zero]
  obtain h | h := mul_eq_zero.mp (hA.symm.trans Nat.card_eq_zero_of_infinite)
  · exact .inr h
  have : Infinite f.toAddMonoidHom.ker :=
    (Nat.card_eq_zero.mp h).resolve_left (not_isEmpty_of_nonempty _)
  have h1 (x : f.toAddMonoidHom.ker) : IsUnit (1 + (x : R ⧸ P ^ e)) := by
    have hx : f x = 0 := by simpa using AddMonoidHom.mem_ker.mp x.property
    simp [hunit, hx]
  have : Infinite (R ⧸ P ^ e)ˣ := Infinite.of_injective (fun x ↦ (h1 x).unit)
    fun x y hxy ↦ by simpa using congrArg Units.val hxy
  exact .inl Nat.card_eq_zero_of_infinite

end Ideal
