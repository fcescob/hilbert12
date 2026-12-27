import Research.Ground

/-! After computing the finite residue rows, their remaining sign and phase
comparison uses only natural-number arithmetic. The factors 4 and k! clear the
sign and the individual letter orders, h clears the quotient character. -/
namespace TorsionFields.RayWave
open Complex Finset

def residueTest (k h e t b : ℕ) (m u j : Fin k → ℕ) : Bool :=
  let D := 4 * k.factorial * h
  decide ((D/h*b + D/4*e) % D = (D/4*t*e + ∑ l, D/(m l)*j l*u l) % D)

private lemma roots_compatible {m n : ℕ} [NeZero m] [NeZero n] (h : m ∣ n) :
    principal n ^ (n / m) = principal m := by
  have he : (↑(n / m) : ℂ) * m = n := by exact_mod_cast Nat.div_mul_cancel h
  unfold principal Hilbert12.TorsionSeparation.principal
  rw [← Complex.exp_nat_mul]
  congr 1
  have hm : (m : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne _
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne _
  field_simp
  exact he

private lemma equal_powers {n : ℕ} [NeZero n] {a b : ℕ} :
    a % n = b % n ↔ principal n ^ a = principal n ^ b := by
  have h := principal_primitive n
  rw [pow_eq_pow_mod a h.pow_eq_one,pow_eq_pow_mod b h.pow_eq_one]
  exact ⟨congrArg (principal n ^ ·),h.pow_inj (Nat.mod_lt _ (NeZero.pos _))
    (Nat.mod_lt _ (NeZero.pos _))⟩

private lemma fourth : principal 4 = I := by
  unfold principal Hilbert12.TorsionSeparation.principal
  convert! exp_pi_div_two_mul_I using 2
  push_cast; ring

namespace Code
variable {G : Type} [Group G] [Fintype G]

/-- The arithmetic test consumes exponents, not approximations of complex
numbers. Neither logarithms nor numerical equality tests are needed. -/
theorem residueTest_iff (χ : G →* ℂ) (P : Packet) (r : PacketRow G P)
    (b : ℕ) (j : Fin P.k → ℕ) (hb : χ r.1 = principal (Fintype.card G) ^ b)
    (hj : ∀ l, (r.2.2 l).val.val = principal (P.u.2 l).1.m ^ j l) :
    residueTest P.k (Fintype.card G) P.u.1.val r.2.1.val.val b
      (fun l => (P.u.2 l).1.m) (fun l => (P.u.2 l).2.val) j = true ↔ χ r.1 = rowMode P r := by
  let D := P.width * Fintype.card G
  have hD : 0 < D := Nat.mul_pos (NeZero.pos P.width) Fintype.card_pos
  let : NeZero D := ⟨hD.ne'⟩
  have hd : 4 ∣ D := dvd_mul_of_dvd_left (dvd_mul_right 4 _) _
  have hg : Fintype.card G ∣ D := dvd_mul_left _ _
  have hm (l : Fin P.k) : (P.u.2 l).1.m ∣ D := dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right (Nat.dvd_factorial (NeZero.pos _) (P.u.2 l).1.hi) _) _
  rw [residueTest,decide_eq_true_eq]
  change ((D / Fintype.card G * b + D/4 * P.u.1.val) % D =
    (D/4*r.2.1.val.val*P.u.1.val + ∑ l, D/(P.u.2 l).1.m*j l*(P.u.2 l).2.val) % D) ↔ _
  rw [equal_powers (n := D),pow_add,pow_add,
    pow_mul _ (D / Fintype.card G),roots_compatible hg,pow_mul _ (D/4),
    pow_mul _ (D/4 * _),pow_mul _ (D/4),roots_compatible hd,fourth,← prod_pow_eq_pow_sum,
    rowMode,hb,div_pow,div_mul_eq_mul_div,eq_div_iff (pow_ne_zero _ I_ne_zero)]
  refine iff_of_eq (congrArg (_ = ·) (congrArg (_ * ·) (prod_congr rfl fun l _ => ?_)))
  rw [pow_mul,pow_mul,roots_compatible (hm l),hj l]

/-- The exponents in the previous lemma always exist in their respective
finite ranges. They may be recorded when the quotient and the row are formed. -/
theorem residue_exponents (χ : G →* ℂ) (P : Packet) (r : PacketRow G P) :
    (∃ b < Fintype.card G, χ r.1 = principal (Fintype.card G) ^ b) ∧
    ∃ j : Fin P.k → ℕ, ∀ l, j l < (P.u.2 l).1.m ∧
      (r.2.2 l).val.val = principal (P.u.2 l).1.m ^ j l := by
  have hp : χ r.1 ^ Fintype.card G = 1 := by rw [← map_pow,pow_card_eq_one,map_one]
  obtain ⟨b,hb,he⟩ := (principal_primitive _).eq_pow_of_pow_eq_one hp
  choose j hj hj' using fun l => (principal_primitive (P.u.2 l).1.m).eq_pow_of_pow_eq_one
    ((mem_rootsOfUnity' _ _).mp (r.2.2 l).property)
  exact ⟨⟨b,hb,he.symm⟩,j,fun l => ⟨hj l,(hj' l).symm⟩⟩

end Code
end TorsionFields.RayWave
