import Universal.FiveArithmetic

noncomputable section
namespace TorsionFields.Five

lemma coord_fst (z : Zsqrtd 3) : (coord z).1 = z.re + z.im * r := rfl

lemma coord_snd (z : Zsqrtd 3) : (coord z).2 = z.re - z.im * r :=
  (congrArg ((z.re : ZMod p) + ·) (mul_neg (z.im : ZMod p) r)).trans (sub_eq_add_neg _ _).symm

private lemma two_ne_zero_mod_p : (2 : ZMod p) ≠ 0 := by decide
private lemma r_ne_zero : r ≠ 0 := by decide

lemma coord_surjective : Function.Surjective coord := by
  intro z
  refine ⟨⟨((z.1 + z.2) / 2).val, ((z.1 - z.2) / (2 * r)).val⟩, ?_⟩
  apply Prod.ext <;> simp only [coord_fst, coord_snd, Int.cast_natCast, ZMod.natCast_zmod_val] <;>
    field_simp [two_ne_zero_mod_p, r_ne_zero] <;> ring

lemma coord_eq_zero_iff (z : Zsqrtd 3) : coord z = 0 ↔ (p : Zsqrtd 3) ∣ z := by
  constructor
  · intro h
    have hp : (z.re : ZMod p) + z.im * r = 0 := (coord_fst z).symm.trans (congrArg Prod.fst h)
    have hm : (z.re : ZMod p) - z.im * r = 0 := (coord_snd z).symm.trans (congrArg Prod.snd h)
    have hre : (z.re : ZMod p) = 0 := by
      apply mul_left_cancel₀ two_ne_zero_mod_p
      linear_combination hp + hm
    have him : (z.im : ZMod p) = 0 := by
      apply mul_left_cancel₀ (mul_ne_zero two_ne_zero_mod_p r_ne_zero)
      linear_combination hp - hm
    obtain ⟨x, hx⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hre
    obtain ⟨y, hy⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp him
    exact ⟨⟨x, y⟩, Zsqrtd.ext (by simp [hx]) (by simp [hy])⟩
  · rintro ⟨x, rfl⟩
    rw [map_mul, map_natCast, show (p : ZMod p × ZMod p) = 0 from
      Prod.ext (ZMod.natCast_self p) (ZMod.natCast_self p), zero_mul]

lemma omega3_val : omega3 = 79185699116 := by
  have h37 : (37 : ZMod p) ≠ 0 := by decide
  unfold omega3 r
  field_simp [two_ne_zero_mod_p, h37]
  unfold p
  reduce_mod_char

lemma omega3_ne_one : omega3 ≠ 1 := by rw [omega3_val]; decide

lemma omega3_cube : omega3 ^ 3 = 1 := by
  rw [omega3_val]
  unfold p
  reduce_mod_char

lemma omega3_primitive : IsPrimitiveRoot omega3 3 :=
  IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime omega3_cube omega3_ne_one)

lemma coord_plus11 : coord plus11 = (1 + 2 * r, 1 - 2 * r) := by
  apply Prod.ext <;> simp [coord_fst, coord_snd, plus11]

lemma coord_minus11 : coord minus11 = (1 - 2 * r, 1 + 2 * r) := by
  apply Prod.ext <;> simp [coord_fst, coord_snd, minus11, sub_eq_add_neg]

lemma coord_plus11_norm : (coord plus11).1 * (coord plus11).2 = -11 := by
  rw [coord_plus11]
  decide

lemma coord_minus11_norm : (coord minus11).1 * (coord minus11).2 = -11 := by
  rw [coord_minus11]
  decide

lemma coord_plus11_unit : IsUnit (coord plus11) := by
  rw [Prod.isUnit_iff, isUnit_iff_ne_zero, isUnit_iff_ne_zero, ← mul_ne_zero_iff, coord_plus11_norm]
  decide

lemma coord_minus11_unit : IsUnit (coord minus11) := by
  rw [Prod.isUnit_iff, isUnit_iff_ne_zero, isUnit_iff_ne_zero, ← mul_ne_zero_iff, coord_minus11_norm]
  decide

lemma residueChar_coord_plus11 : residueChar (coord plus11) = omega3 ^ 2 := by
  have h : (coord plus11).1 / (coord plus11).2 = 33914577360 := by
    rw [div_eq_iff (Prod.isUnit_iff.mp coord_plus11_unit).2.ne_zero, coord_plus11]
    decide
  rw [residueChar, h, omega3_val]
  unfold n₃ p
  reduce_mod_char

lemma residueChar_coord_minus11 : residueChar (coord minus11) = omega3 := by
  have h : residueChar (coord minus11) = (residueChar (coord plus11))⁻¹ := by
    rw [residueChar, residueChar, coord_minus11, coord_plus11, ← inv_pow, inv_div]
  rw [h, residueChar_coord_plus11]
  apply inv_eq_of_mul_eq_one_right
  rw [← pow_succ, omega3_cube]

lemma residueChar_cube {z : ZMod p × ZMod p} (hz : IsUnit z) : residueChar z ^ 3 = 1 := by
  obtain ⟨hx, hy⟩ := Prod.isUnit_iff.mp hz
  rw [residueChar, ← pow_mul, show n₃ * 3 = p - 1 by decide]
  exact ZMod.pow_card_sub_one_eq_one (div_ne_zero hx.ne_zero hy.ne_zero)

lemma residueChar_mul (z w : ZMod p × ZMod p) :
    residueChar (z * w) = residueChar z * residueChar w := by
  change (z.1 * w.1 / (z.2 * w.2)) ^ n₃ = (z.1 / z.2) ^ n₃ * (w.1 / w.2) ^ n₃
  rw [← div_mul_div_comm, mul_pow]

lemma residueChar_pow (z : ZMod p × ZMod p) (a : ℕ) :
    residueChar (z ^ a) = residueChar z ^ a := by
  rw [residueChar, residueChar, Prod.pow_fst, Prod.pow_snd, ← div_pow, pow_right_comm]

/-- The two primes above 11 realize independently any norm and any cubic character. -/
lemma exists_plus11_minus11_powers (x y : ZMod p) (hx : x ≠ 0) (hy : y ^ 3 = 1) :
    ∃ a b : ℕ, (coord plus11 ^ a * coord minus11 ^ b).1 *
      (coord plus11 ^ a * coord minus11 ^ b).2 = x ∧
      residueChar (coord plus11 ^ a * coord minus11 ^ b) = y := by
  have : NeZero (p - 1) := ⟨by decide⟩
  have hgen : IsPrimitiveRoot (-11 : ZMod p) (p - 1) :=
    IsPrimitiveRoot.iff_orderOf.mpr orderOf_neg_eleven
  obtain ⟨k, _, hk⟩ := hgen.eq_pow_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hx)
  -- Transfer a factors from the minus prime to the plus prime, preserving the norm.
  have hroot : (y / omega3 ^ k) ^ 3 = 1 := by
    rw [div_pow, hy, pow_right_comm, omega3_cube, one_pow, div_one]
  obtain ⟨a, ha, he⟩ := omega3_primitive.eq_pow_of_pow_eq_one hroot
  let b := k + (p - 1) - a
  have hab : a + b = k + (p - 1) := Nat.add_sub_of_le (by have := p_gt_three; omega)
  have hw : omega3 ≠ 0 := (omega3_primitive.isUnit (by decide)).ne_zero
  refine ⟨a, b, ?_, ?_⟩
  · change ((coord plus11 ^ a).1 * (coord minus11 ^ b).1) *
      ((coord plus11 ^ a).2 * (coord minus11 ^ b).2) = x
    rw [mul_mul_mul_comm, Prod.pow_fst, Prod.pow_snd, Prod.pow_fst, Prod.pow_snd,
      ← mul_pow, ← mul_pow, coord_plus11_norm, coord_minus11_norm, ← pow_add, hab,
      pow_add, hgen.pow_eq_one, mul_one, hk]
  · rw [residueChar_mul, residueChar_pow, residueChar_pow, residueChar_coord_plus11,
      residueChar_coord_minus11, sq, mul_pow, mul_assoc, ← pow_add, hab, pow_add,
      ZMod.pow_card_sub_one_eq_one hw, mul_one]
    exact (eq_div_iff (pow_ne_zero k hw)).mp he

lemma exists_plus11_minus11_powers_of_isUnit (z : ZMod p × ZMod p) (hz : IsUnit z) :
    ∃ a b : ℕ, (coord plus11 ^ a * coord minus11 ^ b).1 *
      (coord plus11 ^ a * coord minus11 ^ b).2 = z.1 * z.2 ∧
      residueChar (coord plus11 ^ a * coord minus11 ^ b) = residueChar z := by
  obtain ⟨hx, hy⟩ := Prod.isUnit_iff.mp hz
  exact exists_plus11_minus11_powers _ _ (mul_ne_zero hx.ne_zero hy.ne_zero) (residueChar_cube hz)

end TorsionFields.Five
