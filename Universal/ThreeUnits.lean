import Universal.FiveArithmetic
import Mathlib.NumberTheory.Pell
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

noncomputable section
namespace TorsionFields.Five

private lemma unit_norm_one (u : (Zsqrtd 3)ˣ) : u.val.norm = 1 := by
  rcases Int.isUnit_eq_one_or ((Zsqrtd.isUnit_iff_norm_isUnit _).mp u.isUnit) with h | h
  · exact h
  · have hm := congrArg (Int.castRingHom (ZMod 3)) h
    simp only [Zsqrtd.norm_def, Int.coe_castRingHom, Int.cast_sub, Int.cast_mul, Int.cast_ofNat,
      Int.cast_neg, Int.cast_one] at hm
    have h3 : ∀ a b : ZMod 3, a * a - 3 * b * b ≠ -1 := by decide
    exact False.elim (h3 u.val.re u.val.im hm)

private def ε : Pell.Solution₁ 3 := Pell.Solution₁.mk 2 1 (by decide)

private lemma ε_fundamental : Pell.IsFundamental ε := by
  refine ⟨by decide, by decide, ?_⟩
  intro b hb
  change 2 ≤ b.x
  omega

private def pellFirst : Pell.Solution₁ 3 →* ZMod p where
  toFun a := (coord (a : Zsqrtd 3)).1
  map_one' := congrArg Prod.fst (map_one coord)
  map_mul' a b := congrArg Prod.fst (map_mul coord (a : Zsqrtd 3) (b : Zsqrtd 3))

private lemma pellFirst_ε : pellFirst ε = 2 + r := by
  change ((2 : ℤ) : ZMod p) + ((1 : ℤ) : ZMod p) * r = 2 + r
  rw [Int.cast_ofNat, Int.cast_one, one_mul]

private lemma primitive_ε : IsPrimitiveRoot (pellFirst ε) n₃ := by
  rw [pellFirst_ε, IsPrimitiveRoot.iff_orderOf]
  exact orderOf_two_add_r

private lemma pellFirst_pow (a : Pell.Solution₁ 3) : pellFirst a ^ n₃ = 1 := by
  obtain ⟨k, hk⟩ := ε_fundamental.eq_zpow_or_neg_zpow a
  have h : pellFirst (ε ^ k) ^ n₃ = 1 := by
    rw [map_zpow, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
      primitive_ε.pow_eq_one, one_zpow]
  rcases hk with rfl | rfl
  · exact h
  · have hneg : pellFirst (-(ε ^ k)) = -pellFirst (ε ^ k) :=
      congrArg Prod.fst (map_neg coord ((ε ^ k : Pell.Solution₁ 3) : Zsqrtd 3))
    have heven : Even n₃ := even_iff_two_dvd.mpr (by decide)
    rw [hneg]
    exact (heven.neg_pow (pellFirst (ε ^ k))).trans h

private lemma pell_coord_mul (a : Pell.Solution₁ 3) :
    (coord (a : Zsqrtd 3)).1 * (coord (a : Zsqrtd 3)).2 = 1 := by
  change ((a.x : ZMod p) + a.y * r) * ((a.x : ZMod p) + a.y * -r) = 1
  have h := congrArg (Int.castRingHom (ZMod p)) a.prop
  simp only [Int.coe_castRingHom, Int.cast_sub, Int.cast_pow, Int.cast_mul, Int.cast_ofNat,
    Int.cast_one] at h
  have norm_identity {R : Type} [CommRing R] (x y t : R) :
      (x + y * t) * (x + y * -t) = x ^ 2 - t ^ 2 * y ^ 2 := by ring
  calc
    _ = (a.x : ZMod p) ^ 2 - r ^ 2 * (a.y : ZMod p) ^ 2 := norm_identity _ _ r
    _ = 1 := by rw [show r ^ 2 = 3 from r_sq]; exact h

/-- The reductions of the global units are exactly the pairs with trivial norm and character. -/
theorem coord_unit_iff (z : ZMod p × ZMod p) :
    (∃ u : (Zsqrtd 3)ˣ, coord u.val = z) ↔ z.1 * z.2 = 1 ∧ residueChar z = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    let a : Pell.Solution₁ 3 := ⟨u.val, Zsqrtd.norm_eq_one_iff_mem_unitary.mp (unit_norm_one u)⟩
    have hm : (coord u.val).1 * (coord u.val).2 = 1 := pell_coord_mul a
    have hp : (coord u.val).1 ^ n₃ = 1 := pellFirst_pow a
    refine ⟨hm, ?_⟩
    rw [residueChar, eq_inv_of_mul_eq_one_right hm, div_inv_eq_mul, mul_pow, hp, one_mul]
  · rintro ⟨hm, hχ⟩
    rw [residueChar, eq_inv_of_mul_eq_one_right hm, div_inv_eq_mul, mul_pow] at hχ
    -- The n₃-th power has both square and cube equal to one.
    have hp := ZMod.pow_card_sub_one_eq_one (left_ne_zero_of_mul_eq_one hm)
    rw [show p - 1 = n₃ + n₃ + n₃ by decide, pow_add, pow_add, hχ, one_mul] at hp
    let : NeZero n₃ := ⟨by decide⟩
    obtain ⟨i, -, hi⟩ := primitive_ε.eq_pow_of_pow_eq_one hp
    let a := ε ^ i
    have ha : (coord (a : Zsqrtd 3)).1 = z.1 := by
      change pellFirst (ε ^ i) = z.1
      rw [map_pow, hi]
    refine ⟨Unitary.toUnits (R := Zsqrtd 3) a, ?_⟩
    change coord (a : Zsqrtd 3) = z
    apply Prod.ext ha
    rw [eq_inv_of_mul_eq_one_right (pell_coord_mul a), ha, eq_inv_of_mul_eq_one_right hm]

end TorsionFields.Five
