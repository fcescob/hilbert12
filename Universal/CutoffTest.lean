import Universal.Quantitative

/-! Section 8. An executable comparison and doubling search. The number field
enters only in the specialization of the numeric inputs and its correctness proof. -/
namespace TorsionFields.Budget
open Module Hilbert12 DivisionFrobenius DivisionFrobenius.Families

/- Keep the large powers in B factored. Bounds for their binary logarithms
usually decide the comparison without constructing even W_* or 8^J. -/
private structure Tower where
  r : ℕ
  D₀ : ℕ
  base : ℕ
  supportExp : ℕ
  towerExp : ℕ
  Istar : ℕ

namespace Tower
variable (t : Tower)

private def Wstar := t.base * t.D₀ ^ t.supportExp
private def Tstar := t.D₀ ^ t.r * t.Wstar ^ t.towerExp
private def B := t.Istar * t.r * t.Tstar

private def exponent (log : ℕ → ℕ) :=
  log (t.Istar * t.r) + (log t.D₀ * t.r +
    (log t.base + log t.D₀ * t.supportExp) * t.towerExp)

private lemma upper : t.B ≤ 2 ^ t.exponent (Nat.clog 2) := by
  simp only [B, Tstar, Wstar, exponent, pow_add, pow_mul]
  gcongr <;> exact Nat.le_pow_clog Nat.one_lt_two _

private lemma lower (hi : 0 < t.Istar * t.r) (hd : 0 < t.D₀) (hb : 0 < t.base) :
    2 ^ t.exponent (Nat.log 2) ≤ t.B := by
  simp only [B, Tstar, Wstar, exponent, pow_add, pow_mul]
  gcongr <;> apply Nat.pow_log_le_self <;> exact ne_of_gt (by assumption)

/-- The numerators X, Y, Z already include the common scale factor 100 J³.
The two shortcuts certify strict failure or success; otherwise compare exactly. -/
private def check (X Y Z u v w : ℕ) (ρ : ℚ) : Bool :=
  if 1 < ρ ∧ 0 < X ∧ 0 < t.Istar * t.r ∧ 0 < t.D₀ ∧ 0 < t.base ∧
      u < Nat.log 2 X + t.exponent (Nat.log 2) then false
  else if 1 < ρ ∧ Nat.clog 2 (3*X) + t.exponent (Nat.clog 2) ≤ u ∧
      ⌈1 / (ρ - 1)⌉₊ * Nat.clog 2 (3*Y) ≤ v ∧ Nat.clog 2 (3*Z) ≤ w then true
  else decide (((X * t.B : ℕ) : ℚ) / 2^u + (Y:ℚ) * ρ⁻¹^v + (Z:ℚ) / 2^w ≤ 1)

private lemma third {x n : ℕ} (h : 3*x ≤ 2^n) : (x:ℚ) / 2^n ≤ 1/3 := by
  rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul, mul_comm]
  exact_mod_cast h

/-- Bernoulli gives at least one doubling per ⌈1/(ρ-1)⌉ steps. -/
private lemma shift_third {ρ : ℚ} (hρ : 1 < ρ) {Y v : ℕ}
    (h : ⌈1 / (ρ - 1)⌉₊ * Nat.clog 2 (3*Y) ≤ v) : (Y:ℚ) * ρ⁻¹^v ≤ 1/3 := by
  let n := ⌈1 / (ρ - 1)⌉₊
  have hn : 1 ≤ (n:ℚ) * (ρ - 1) := (div_le_iff₀ (sub_pos.mpr hρ)).mp (Nat.le_ceil _)
  have hpow : 2 ≤ ρ^n := by
    have hb := one_add_mul_le_pow (show -2 ≤ ρ - 1 by linarith) n
    rw [add_sub_cancel] at hb
    linarith
  rw [inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by norm_num),
    one_mul, mul_comm]
  calc
    _ ≤ (2:ℚ) ^ Nat.clog 2 (3*Y) := by exact_mod_cast Nat.le_pow_clog Nat.one_lt_two (3*Y)
    _ ≤ (ρ^n) ^ Nat.clog 2 (3*Y) := by gcongr
    _ ≤ ρ^v := by rw [← pow_mul]; exact pow_le_pow_right₀ hρ.le h

private lemma check_iff (X Y Z u v w : ℕ) (ρ : ℚ) :
    t.check X Y Z u v w ρ = true ↔
    ((X * t.B : ℕ) : ℚ) / 2^u + (Y:ℚ) * ρ⁻¹^v + (Z:ℚ) / 2^w ≤ 1 := by
  unfold check
  split
  · rename_i h
    obtain ⟨hρ,hX,hi,hd,hb,hu⟩ := h
    have hlt : 2^u < X * t.B := by
      refine (pow_lt_pow_right₀ Nat.one_lt_two hu).trans_le ?_
      rw [pow_add]
      exact Nat.mul_le_mul (Nat.pow_log_le_self _ hX.ne') (t.lower hi hd hb)
    have hx : 1 < ((X * t.B : ℕ) : ℚ) / 2^u := by
      rw [lt_div_iff₀ (by positivity), one_mul]
      exact_mod_cast hlt
    exact iff_of_false Bool.false_ne_true (not_le_of_gt
      (lt_add_of_lt_of_nonneg (lt_add_of_lt_of_nonneg hx (by positivity)) (by positivity)))
  · split
    · rename_i h
      obtain ⟨hρ,hu,hv,hw⟩ := h
      have hx : 3 * (X * t.B) ≤ 2^u := by
        refine le_trans ?_ (Nat.pow_le_pow_right Nat.zero_lt_two hu)
        rw [pow_add, ← mul_assoc]
        exact Nat.mul_le_mul (Nat.le_pow_clog Nat.one_lt_two _) t.upper
      have hz := (Nat.clog_le_iff_le_pow Nat.one_lt_two).mp hw
      exact iff_of_true rfl ((add_le_add (add_le_add (third hx) (shift_third hρ hv))
        (third hz)).trans (by norm_num))
    · exact decide_eq_true_iff

private def atLevel (d H C fmass : ℕ) (ρ : ℚ) (J : ℕ) : Bool :=
  let M := 100 * J^3
  t.check (M * (2*t.r*C) * (d*t.r*H^(d-1))) (M * (2*C)) (M * (J+1) * fmass)
    (3*J/t.r) (J-d+1) (3*J) ρ

private lemma atLevel_iff (d H C fmass : ℕ) (ρ : ℚ) {J : ℕ} (hJ : 0 < J) :
    t.atLevel d H C fmass ρ J = true ↔
    2 * (t.r:ℝ) * C * ((t.B:ℝ) * d * t.r * (H:ℝ)^(d-1) / 2^(3*J/t.r)) +
      2 * C * ((ρ:ℝ)⁻¹)^(J-d+1) + ((J:ℝ)+1) * fmass / 8^J ≤ 1/(100*(J:ℝ)^3) := by
  rw [atLevel, check_iff, ← Rat.cast_le (K := ℝ), le_div_iff₀ (by positivity)]
  push_cast
  rw [show (2:ℝ)^(3*J) = 8^J by rw [pow_mul]; norm_num]
  ring_nf

end Tower

/-- The exact §8 comparison on integer and rational inputs. Here `delta` is
|disc K|, `F` the finite modulus norm, and `h` the quotient order. -/
def cutoffTest (d D H fmass : ℕ) (ρ : ℚ) (delta F h J : ℕ) : Bool :=
  let r := 2*h+2
  if d ≤ J ∧ r ≤ J then
    let b := d*r
    let D₀ := delta^r * 2^(b*(r-1))
    let l := Nat.clog 2 D₀
    let Istar := (2*H)^(d*(d-1)*r) * 2^(b*(r-1))
    let C := d * D^(d-1) * (2*H)^(d*(d-1)/2) * r * 2^(r*(r-1)/2)
    let t : Tower := ⟨r, D₀, F * r.factorial, 2*r^2*(l+b), 3*b*r, Istar⟩
    t.atLevel d H C fmass ρ J
  else false

/-- Search the powers of two in increasing order. The existence proof is erased;
the only decision procedure used by `Nat.find` is Boolean equality. -/
def cutoffLevel (d D H fmass : ℕ) (ρ : ℚ) (delta F h : ℕ)
    (ok : ∃ j : ℕ, cutoffTest d D H fmass ρ delta F h (2^j) = true) : ℕ :=
  2 ^ Nat.find ok

theorem cutoffLevel_spec (d D H fmass : ℕ) (ρ : ℚ) (delta F h : ℕ)
    (ok : ∃ j : ℕ, cutoffTest d D H fmass ρ delta F h (2^j) = true) :
    cutoffTest d D H fmass ρ delta F h (cutoffLevel d D H fmass ρ delta F h ok) = true :=
  Nat.find_spec ok

variable {K : Type} [Field K] [NumberField K] {x : K}

theorem cutoffTest_iff_ready (A : Data x) (m : Modulus K) (h J : ℕ) :
    cutoffTest (finrank ℚ K) A.D A.H A.fmass A.ρ (NumberField.discr K).natAbs
      m.finite.absNorm h J = true ↔ Ready A m h J := by
  unfold cutoffTest Ready
  dsimp only
  split
  · rename_i hJ
    rw [Tower.atLevel_iff _ _ _ _ _ _ (by omega)]
    exact ⟨fun he => ⟨hJ.1, hJ.2, he⟩, fun hf => hf.error⟩
  · rename_i hJ
    exact iff_of_false Bool.false_ne_true (fun hf => hJ ⟨hf.dim, hf.order⟩)

theorem cutoffTest_succeeds (A : Data x) (m : Modulus K) (h : ℕ) :
    ∃ j : ℕ, cutoffTest (finrank ℚ K) A.D A.H A.fmass A.ρ (NumberField.discr K).natAbs
      m.finite.absNorm h (2^j) = true := by
  obtain ⟨j,hj⟩ := exists_fits_pow_two A (two_le_R h) (height_pos m (R h))
  exact ⟨j, (cutoffTest_iff_ready A m h _).mpr hj⟩

/-- Specialization of `cutoffLevel` to abstract field invariants. -/
noncomputable def level (A : Data x) (m : Modulus K) (h : ℕ) : ℕ :=
  cutoffLevel (finrank ℚ K) A.D A.H A.fmass A.ρ (NumberField.discr K).natAbs
    m.finite.absNorm h (cutoffTest_succeeds A m h)

theorem level_ready (A : Data x) (m : Modulus K) (h : ℕ) : Ready A m h (level A m h) :=
  (cutoffTest_iff_ready A m h _).mp (cutoffLevel_spec _ _ _ _ _ _ _ _ (cutoffTest_succeeds A m h))

end TorsionFields.Budget
