import Universal.HolomorphicBit
import Universal.ConeBasic

noncomputable section
open Finset Complex
open scoped Classical
namespace TorsionFields

variable {k : ℕ} {X q w : ℂ}

lemma norm_mul_arg_le (p : Block k) (hx : ‖X‖ < 1) (hw : ‖w‖ < 2) (v : (ZMod p.m)ˣ) :
    ‖w * p.arg X v‖ ≤ 1 / (k : ℝ)^2 := by
  have hk : (2 : ℝ) ≤ k := by exact_mod_cast p.lo.trans p.hi
  rw [norm_mul]
  calc
    _ ≤ 2 * (1 / (100 * (k : ℝ)^3)) :=
      mul_le_mul hw.le (norm_arg p hx v) (norm_nonneg _) (by norm_num)
    _ ≤ _ := by
      have hk' : (0 : ℝ) < k := by linarith
      field_simp
      linarith

lemma arg_mem_slitPlane (p : Block k) (hx : ‖X‖ < 1) (hw : ‖w‖ < 2) (v : (ZMod p.m)ˣ) :
    1 + w * p.arg X v ∈ slitPlane := by
  have hk : (2 : ℝ) ≤ k := by exact_mod_cast p.lo.trans p.hi
  apply mem_slitPlane_of_norm_lt_one
  exact (norm_mul_arg_le p hx hw v).trans_lt (div_lt_self zero_lt_one (by nlinarith))

lemma root_pow_eq_base (p : Block k) (hx : ‖X‖ < 1) (hw : ‖w‖ < 2) (v : (ZMod p.m)ˣ) :
    p.root X w v ^ p.m = 1 + w * p.arg X v := by
  have hm : (p.m : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p.m
  rw [Block.root, ← Complex.exp_nat_mul, mul_div_cancel₀ _ hm,
    exp_log (slitPlane_ne_zero (arg_mem_slitPlane p hx hw v))]

private lemma norm_root_pow_le (p : Block k) (hx : ‖X‖ < 1) (hw : ‖w‖ < 2)
    (v : (ZMod p.m)ˣ) (a : ZMod p.m) :
    ‖p.root X w v ^ a.val‖ ≤ Real.exp (1 / (k : ℝ)^2) := by
  rw [norm_pow]
  rcases le_total ‖p.root X w v‖ 1 with h | h
  · exact (pow_le_one₀ (norm_nonneg _) h).trans (Real.one_le_exp (by positivity))
  calc
    _ ≤ ‖p.root X w v‖ ^ p.m := pow_le_pow_right₀ h (ZMod.val_lt a).le
    _ = ‖1 + w * p.arg X v‖ := by rw [← norm_pow, root_pow_eq_base p hx hw]
    _ ≤ ‖(1 : ℂ)‖ + ‖w * p.arg X v‖ := norm_add_le _ _
    _ ≤ _ := by rw [norm_one]; linarith [norm_mul_arg_le p hx hw v, Real.add_one_le_exp (1 / (k : ℝ)^2)]

private lemma norm_R_bound (p : Block k) (hx : ‖X‖ < 1) (hw : ‖w‖ < 2) (a : ZMod p.m) :
    ‖p.R X w a‖ ≤ Real.exp (1 / (k : ℝ)^2) ^ k := by
  rw [Block.R, Hilbert12.Circular.R, norm_prod]
  calc
    _ ≤ ∏ _v : (ZMod p.m)ˣ, Real.exp (1 / (k : ℝ)^2) :=
      prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun v _ => norm_root_pow_le p hx hw v _)
    _ ≤ _ := by
      rw [prod_const, card_univ, ZMod.card_units_eq_totient]
      exact pow_le_pow_right₀ (Real.one_le_exp (by positivity)) ((Nat.totient_le _).trans p.hi)

private lemma norm_mean_le {α : Type} [Fintype α] {f : α → ℂ} {M : ℝ}
    (h : ∀ i, ‖f i‖ ≤ M) (hc : 0 < Fintype.card α) :
    ‖(∑ i, f i) / (Fintype.card α : ℂ)‖ ≤ M := by
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity), mul_comm]
  refine (norm_sum_le _ _).trans ?_
  simpa using sum_le_sum (s := univ) (g := fun _ => M) (fun i _ => h i)

theorem norm_B_uniform (hk : 2 ≤ k) (hx : ‖X‖ < 1) (hw : w ∈ slit) :
    ‖B k X w‖ ≤ 4 * Real.exp 1 := by
  have hC (p : Block k) : ‖p.C X w‖ ≤ Real.exp (1 / (k : ℝ)^2) ^ k := by
    have hc : 0 < Fintype.card (ZMod p.m) := by rw [ZMod.card]; exact NeZero.pos _
    simpa only [Block.C, ZMod.card] using norm_mean_le (norm_R_bound p hx hw.1) hc
  have hbit : ‖1 + bit w‖ ≤ 4 := by
    have := norm_add_le (1 : ℂ) (bit w)
    rw [norm_one] at this
    linarith [norm_bit_le hw]
  have he : (Real.exp (1 / (k : ℝ)^2) ^ k) ^ k = Real.exp 1 := by
    rw [← pow_mul, ← Real.exp_nat_mul, Nat.cast_mul, ← sq, mul_div_cancel₀ _ (by positivity)]
  rw [B, norm_mul, norm_pow]
  exact mul_le_mul hbit ((pow_le_pow_left₀ (norm_nonneg _) (norm_mean_le hC (card_pos hk)) k).trans_eq he)
    (by positivity) (by norm_num)

private lemma norm_one_sub_pow {R : ℝ} (hR : 1 ≤ R) (hq : ‖q‖ ≤ R)
    {j : ℕ} (hj : j < k) : ‖1 - q^j‖ ≤ (2*R)^k := by
  calc
    _ ≤ ‖(1 : ℂ)‖ + ‖q^j‖ := norm_sub_le _ _
    _ ≤ 2 * R^j := by
      rw [norm_one, norm_pow, two_mul]
      exact add_le_add (one_le_pow₀ hR) (pow_le_pow_left₀ (norm_nonneg _) hq _)
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul (le_self_pow₀ (by norm_num) (by omega)) (pow_le_pow_right₀ hR hj.le)
        (by positivity) (by positivity)

theorem norm_W_annulus (k : ℕ) {R : ℝ} (hR : 1 ≤ R) (hq : ‖q‖ ≤ R) (hqi : ‖q⁻¹‖ ≤ R) :
    ‖W q k‖ ≤ (2*R)^(2*k^2) := by
  rw [W, norm_prod]
  calc
    _ ≤ ∏ _j ∈ Ico 1 k, ((2*R)^k)^2 := by
      refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j hj => ?_
      rw [norm_mul, ← inv_pow, sq]
      exact mul_le_mul (norm_one_sub_pow hR hq (mem_Ico.mp hj).2)
        (norm_one_sub_pow hR hqi (mem_Ico.mp hj).2) (norm_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [prod_const, Nat.card_Ico, ← pow_mul, ← pow_mul]
      refine pow_le_pow_right₀ (by linarith) ?_
      calc
        _ ≤ k * (2 * k) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
        _ = 2 * k^2 := by ring

/-- The factorial gives a geometric majorant with an explicit annulus constant. -/
def termMajorant (R : ℝ) (k : ℕ) : ℝ :=
  4 * Real.exp 1 * Real.exp (4 * R) * (1 / 2)^k

private lemma factorial_bound (k : ℕ) {R : ℝ} (hR : 1 ≤ R) :
    d k * (2*R)^(2*k^2) ≤ Real.exp (4*R) * (1/2)^k := by
  let n := 2*k^2
  calc
    _ = ((4*R)^n / (n.factorial : ℝ)) * (1/2)^n := by
      rw [show (2 : ℝ)*R = (4*R) * (1/2) by ring, mul_pow]
      unfold d Hilbert12.TorsionSeparation.factorialCoeff n
      ring
    _ ≤ _ := mul_le_mul (Real.pow_div_factorial_le_exp (4*R) (by positivity) n)
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (show k ≤ n by unfold n; nlinarith))
      (by positivity) (Real.exp_pos _).le

theorem norm_term_le (k : ℕ) (hx : ‖X‖ < 1) (hw : w ∈ slit) {R : ℝ} (hR : 1 ≤ R)
    (hq : ‖q‖ ≤ R) (hqi : ‖q⁻¹‖ ≤ R) : ‖term k X q w‖ ≤ termMajorant R k := by
  by_cases hk : 2 ≤ k
  · have hd := Hilbert12.TorsionSeparation.factorialCoeff_decay.pos k hk
    rw [term, ite_eq_left hk, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]
    have hw' := (mul_le_mul_of_nonneg_left (norm_W_annulus k hR hq hqi) hd.le).trans (factorial_bound k hR)
    calc
      _ ≤ Real.exp (4 * R) * (1/2)^k * (4 * Real.exp 1) :=
        mul_le_mul hw' (norm_B_uniform hk hx hw) (norm_nonneg _) (by positivity)
      _ = _ := by unfold termMajorant; ring
  · rw [term, ite_eq_right hk, norm_zero]
    unfold termMajorant
    positivity

theorem summable_termMajorant (R : ℝ) : Summable (termMajorant R) :=
  (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_left _

theorem term_majorant_compact {K : Set (ℂ × ℂ × ℂ)} (hK : IsCompact K) (h : K ⊆ domain) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ k (z : ℂ × ℂ × ℂ), z ∈ K → ‖term k z.1 z.2.1 z.2.2‖ ≤ u k := by
  have hc : ContinuousOn (fun z : ℂ × ℂ × ℂ => z.2.1) K := continuous_snd.fst.continuousOn
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn hc
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hc.inv₀ (fun _ hz => (h hz).2.1))
  let R := max 1 (max A B)
  exact ⟨termMajorant R, summable_termMajorant R, fun k z hz => norm_term_le k (h hz).1 (h hz).2.2
    (le_max_left _ _) ((hA z hz).trans (le_max_of_le_right (le_max_left _ _)))
    ((hB z hz).trans (le_max_of_le_right (le_max_right _ _)))⟩

theorem summableLocallyUniformlyOn_term :
    SummableLocallyUniformlyOn (fun k (z : ℂ × ℂ × ℂ) => term k z.1 z.2.1 z.2.2) domain :=
  SummableLocallyUniformlyOn_of_locally_bounded isOpen_domain (fun _ h hK => term_majorant_compact hK h)

theorem summable_term (hx : ‖X‖ < 1) (hq : q ≠ 0) (hw : w ∈ slit) :
    Summable (fun k => term k X q w) := by
  have h : {(X, q, w)} ⊆ domain := Set.singleton_subset_iff.mpr ⟨hx, hq, hw⟩
  obtain ⟨u, hu, hb⟩ := term_majorant_compact isCompact_singleton h
  exact .of_norm_bounded hu (fun k => hb k (X, q, w) (Set.mem_singleton _))

theorem germ_remainder_le (N : ℕ) (hx : ‖X‖ < 1) (hw : w ∈ slit) {R : ℝ} (hR : 1 ≤ R)
    (hq : ‖q‖ ≤ R) (hqi : ‖q⁻¹‖ ≤ R) :
    ‖germ X q w - (2 + q + ∑ k ∈ range N, term k X q w)‖ ≤ 2 * termMajorant R N := by
  have h : Summable (fun k => term k X q w) :=
    .of_norm_bounded (summable_termMajorant R) (fun k => norm_term_le k hx hw hR hq hqi)
  rw [germ, add_sub_add_left_eq_sub, ← h.sum_add_tsum_nat_add N, add_sub_cancel_left]
  have hm := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)).mul_left
    (termMajorant R N)
  calc
    _ ≤ ∑' k : ℕ, termMajorant R N * (1/2)^k := by
      have hb (k : ℕ) : ‖term (k + N) X q w‖ ≤ termMajorant R N * (1/2)^k :=
        (norm_term_le _ hx hw hR hq hqi).trans_eq (by unfold termMajorant; rw [pow_add]; ring)
      have hs := hm.of_nonneg_of_le (fun k => norm_nonneg _) hb
      exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hb hm)
    _ = _ := by rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring

end TorsionFields
