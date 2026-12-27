import Universal.ConeBasic

noncomputable section
open Finset Complex
open scoped Classical
namespace TorsionFields

variable {k : ℕ} {X : ℂ}

/- The logarithms here are sums of the chosen logarithms, not logarithms of products. -/
private def atomLog (p : Block k) (X : ℂ) (a : ZMod p.m) : ℂ :=
  ∑ v : (ZMod p.m)ˣ, ((a * v⁻¹.val).val : ℂ) * (log (1 + p.arg X v) / (p.m : ℂ))

private lemma exp_atomLog (p : Block k) (a : ZMod p.m) :
    exp (atomLog p X a) = p.R X 1 a := by
  simp only [atomLog, exp_sum, exp_nat_mul, Block.R, Hilbert12.Circular.R, Block.root, one_mul]

private lemma norm_atomLog (p : Block k) (hx : ‖X‖ < 1) (a : ZMod p.m) :
    ‖atomLog p X a‖ ≤ 1 / (50 * (k : ℝ)^2) := by
  have hk : 1 ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k from le_trans (by decide : 1 ≤ 2) (p.lo.trans p.hi))
  have hm : 0 < (p.m : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne p.m))
  have hu : Fintype.card (ZMod p.m)ˣ ≤ k := calc
    _ ≤ Fintype.card (ZMod p.m) := Fintype.card_le_of_injective Units.val Units.val_injective
    _ = p.m := ZMod.card _
    _ ≤ k := p.hi
  calc
    ‖atomLog p X a‖ ≤ ∑ _v : (ZMod p.m)ˣ, 1 / (50 * (k : ℝ)^3) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun v _ => ?_)
      have hp := norm_arg p hx v
      have hs : ‖p.arg X v‖ ≤ 1 / 2 := hp.trans (one_div_le_one_div_of_le (by norm_num)
        (by linarith [one_le_pow₀ hk (n := 3)]))
      rw [norm_mul, norm_natCast, norm_div, norm_natCast]
      calc
        _ ≤ (p.m : ℝ) * (‖log (1 + p.arg X v)‖ / p.m) := by
          gcongr
          exact (ZMod.val_lt _).le
        _ = ‖log (1 + p.arg X v)‖ := by field_simp
        _ ≤ 3 / 2 * ‖p.arg X v‖ := norm_log_one_add_half_le_self hs
        _ ≤ 2 * (1 / (100 * (k : ℝ)^3)) := by gcongr; norm_num
        _ = 1 / (50 * (k : ℝ)^3) := by ring
    _ = (Fintype.card (ZMod p.m)ˣ : ℝ) * (1 / (50 * (k : ℝ)^3)) := by
      rw [sum_const, card_univ, nsmul_eq_mul]
    _ ≤ (k : ℝ) * (1 / (50 * (k : ℝ)^3)) := by gcongr
    _ = 1 / (50 * (k : ℝ)^2) := by field_simp

private def atoms (X : ℂ) (v : Fin k → Letter k) : ℂ :=
  ∏ j, (v j).1.R X 1 (v j).2

private lemma atoms_close (hk : 2 ≤ k) (hx : ‖X‖ < 1) (v : Fin k → Letter k) :
    ‖atoms X v - 1‖ ≤ 1 / 20 := by
  let z := ∑ j, atomLog (v j).1 X (v j).2
  have h : atoms X v = exp z := by simp only [z, exp_sum, exp_atomLog, atoms]
  have hkr : 2 ≤ (k : ℝ) := by exact_mod_cast hk
  have hz : ‖z‖ ≤ 1 / 50 := calc
    _ ≤ ∑ _j : Fin k, 1 / (50 * (k : ℝ)^2) :=
      (norm_sum_le _ _).trans (sum_le_sum fun j _ => norm_atomLog (v j).1 hx (v j).2)
    _ = (k : ℝ) * (1 / (50 * (k : ℝ)^2)) := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = 1 / (50 * (k : ℝ)) := by field_simp
    _ ≤ 1 / 50 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  rw [h]
  exact (norm_exp_sub_one_le (by linarith : ‖z‖ ≤ 1)).trans (by linarith)

private lemma cone_half {z : ℂ} (hz : ‖z - 1‖ ≤ 1 / 20) (e : Fin 2) :
    1 / 2 ≤ l (I ^ e.val * z) := by
  have hr := abs_le.mp ((abs_re_le_norm (z - 1)).trans hz)
  have hi := abs_le.mp ((abs_im_le_norm (z - 1)).trans hz)
  simp only [sub_re, one_re, sub_im, one_im, sub_zero] at hr hi
  fin_cases e <;> simp [l] <;> linarith

theorem Block.R_pos (p : Block k) (hx : ‖X‖ < 1) (a : ZMod p.m) : 0 < l (p.R X 1 a) := by
  have hk : (2:ℝ) ≤ k := by exact_mod_cast p.lo.trans p.hi
  have hs : ‖atomLog p X a‖ ≤ 1 / 50 :=
    (norm_atomLog p hx a).trans (one_div_le_one_div_of_le (by norm_num) (by nlinarith))
  have h := cone_half ((norm_exp_sub_one_le (by linarith : ‖atomLog p X a‖ ≤ 1)).trans
    (by linarith)) 0
  simp only [Fin.val_zero,pow_zero,one_mul,exp_atomLog] at h
  exact lt_of_lt_of_le (by norm_num) h

/- Each letter first selects a block uniformly and then a residue uniformly in that block. -/
private def letterMass (a : Letter k) : ℝ :=
  1 / ((a.1.m : ℝ) * Fintype.card (Block k))

private def mass (v : Fin k → Letter k) : ℝ := ∏ j, letterMass (v j)

private lemma mass_sum (hk : 2 ≤ k) : ∑ v : Fin k → Letter k, mass v = 1 := by
  have hc : 0 < (Fintype.card (Block k) : ℝ) := by exact_mod_cast card_pos hk
  have h : ∑ a : Letter k, letterMass a = 1 := by
    rw [Fintype.sum_sigma]
    calc
      _ = ∑ _p : Block k, 1 / (Fintype.card (Block k) : ℝ) := by
        refine sum_congr rfl fun p _ => ?_
        have hm : 0 < (p.m : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne p.m))
        simp only [letterMass, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
        field_simp
      _ = 1 := by rw [sum_const, card_univ, nsmul_eq_mul]; field_simp
  unfold mass
  rw [← Fintype.sum_pow, h, one_pow]

private lemma mass_lower (hk : 2 ≤ k) (v : Fin k → Letter k) :
    1 / ((k : ℝ) * Fintype.card (Block k))^k ≤ mass v := by
  have hc := card_pos hk
  calc
    _ = ∏ _j : Fin k, 1 / ((k : ℝ) * Fintype.card (Block k)) := by
      rw [prod_const, card_univ, Fintype.card_fin, div_pow, one_pow]
    _ ≤ mass v := by
      refine prod_le_prod₀ (fun _ _ => by positivity) fun j _ => ?_
      have hm := (v j).1.lo
      apply one_div_le_one_div_of_le (by positivity)
      gcongr
      exact (v j).1.hi

private lemma mass_nonneg (v : Fin k → Letter k) : 0 ≤ mass v := by
  exact prod_nonneg fun j _ => by unfold letterMass; positivity

private lemma scale_atom (a : Letter k) :
    a.1.R X 1 a.2 / (a.1.m : ℂ) / (Fintype.card (Block k) : ℂ) =
    (letterMass a : ℂ) * a.1.R X 1 a.2 := by
  rw [letterMass, ofReal_div, ofReal_one, ofReal_mul, ofReal_natCast, ofReal_natCast]
  simp only [div_eq_mul_inv, mul_inv]
  ring

private lemma weight_eq (u : Word k) :
    weight X u = (mass u.2 : ℂ) * (I ^ u.1.val * atoms X u.2) := by
  simp only [weight, scale_atom, prod_mul_distrib, mass, ofReal_prod, atoms]
  rw [mul_left_comm]

theorem weight_lower (hk : 2 ≤ k) (hx : ‖X‖ < 1) (u : Word k) :
    1 / (2 * ((k : ℝ) * Fintype.card (Block k))^k) ≤ l (weight X u) := by
  have h := cone_half (atoms_close hk hx u.2) u.1
  have hscale (r : ℝ) (z : ℂ) : l ((r : ℂ) * z) = r * l z := by simp [l, mul_add]
  rw [weight_eq, hscale]
  calc
    _ = 1 / ((k : ℝ) * Fintype.card (Block k))^k * (1 / 2) := by ring
    _ ≤ _ := mul_le_mul (mass_lower hk u.2) h (by norm_num) (mass_nonneg _)

theorem weight_pos (hk : 2 ≤ k) (hx : ‖X‖ < 1) (u : Word k) : 0 < l (weight X u) := by
  have hc := card_pos hk
  exact lt_of_lt_of_le (by positivity) (weight_lower hk hx u)

theorem weight_sum (hk : 2 ≤ k) (hx : ‖X‖ < 1) : ∑ u : Word k, ‖weight X u‖ ≤ 3 := by
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ _e : Fin 2, ∑ v : Fin k → Letter k, mass v * (3 / 2) := by
      refine sum_le_sum fun e _ => sum_le_sum fun v _ => ?_
      rw [weight_eq, norm_mul, norm_real, Real.norm_of_nonneg (mass_nonneg _), norm_mul,
        norm_pow, norm_I, one_pow, one_mul]
      apply mul_le_mul_of_nonneg_left _ (mass_nonneg _)
      have h := (norm_sub_norm_le (atoms X v) 1).trans (atoms_close hk hx v)
      rw [norm_one] at h
      linarith
    _ = 3 := by norm_num [← sum_mul, mass_sum hk]

private lemma mean_pow (X : ℂ) :
    ((∑ p : Block k, p.C X 1) / (Fintype.card (Block k) : ℂ))^k =
    ∑ v : Fin k → Letter k, (mass v : ℂ) * atoms X v := by
  have h : (∑ p : Block k, p.C X 1) / (Fintype.card (Block k) : ℂ) =
      ∑ a : Letter k, (letterMass a : ℂ) * a.1.R X 1 a.2 := by
    rw [Fintype.sum_sigma, Finset.sum_div]
    refine sum_congr rfl fun p _ => ?_
    rw [Block.C, Finset.sum_div, Finset.sum_div]
    exact sum_congr rfl fun a _ => scale_atom ⟨p, a⟩
  rw [h, Fintype.sum_pow]
  simp only [prod_mul_distrib, mass, ofReal_prod, atoms]

private lemma mean_close (hk : 2 ≤ k) (hx : ‖X‖ < 1) :
    ‖((∑ p : Block k, p.C X 1) / (Fintype.card (Block k) : ℂ))^k - 1‖ ≤ 1 / 20 := by
  have hs : (∑ v : Fin k → Letter k, (mass v : ℂ)) = 1 := by
    rw [← ofReal_sum, mass_sum hk, ofReal_one]
  rw [mean_pow, ← hs, ← sum_sub_distrib]
  calc
    _ ≤ ∑ v : Fin k → Letter k, mass v * (1 / 20) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun v _ => ?_)
      rw [← mul_sub_one, norm_mul, norm_real, Real.norm_of_nonneg (mass_nonneg _)]
      exact mul_le_mul_of_nonneg_left (atoms_close hk hx v) (mass_nonneg _)
    _ = 1 / 20 := by rw [← sum_mul, mass_sum hk, one_mul]

theorem norm_B_lower (hk : 2 ≤ k) (hx : ‖X‖ < 1) : 1 < ‖B k X 1‖ := by
  have hI : 4 / 3 ≤ ‖1 + I‖ := by
    have hs : ‖1 + I‖ ^ 2 = 2 := by rw [Complex.sq_norm, normSq_apply]; norm_num
    nlinarith [norm_nonneg (1 + I)]
  rw [B, bit_one, norm_mul]
  refine lt_of_lt_of_le (by norm_num : (1 : ℝ) < 4 / 3 * (19 / 20))
    (mul_le_mul hI ?_ (by norm_num) (norm_nonneg _))
  have h := mean_close hk hx
  rw [norm_sub_rev] at h
  have h' := (norm_sub_norm_le _ _).trans h
  rw [norm_one] at h'
  linarith

theorem norm_B_upper (hk : 2 ≤ k) (hx : ‖X‖ < 1) : ‖B k X 1‖ ≤ 3 := by
  have hI : ‖1 + I‖ ≤ 2 := (norm_add_le _ _).trans (by norm_num)
  rw [B, bit_one, norm_mul]
  refine le_trans (mul_le_mul hI ?_ (norm_nonneg _) (by norm_num))
    (by norm_num : (2 : ℝ) * (21 / 20) ≤ 3)
  have h := (norm_sub_norm_le _ _).trans (mean_close hk hx)
  rw [norm_one] at h
  linarith

end TorsionFields
