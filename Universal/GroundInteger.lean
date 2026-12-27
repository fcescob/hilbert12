import Universal.Ground

noncomputable section
namespace TorsionFields.Ground
open NumberField Finset
open scoped Classical

variable {k : ℕ}

private def clearedProduct (p : Block k) (D : ℕ) (X : ℂ) : ℂ :=
  ∏ v : (ZMod p.m)ˣ, (8 * (D : ℂ))^k * (1 + p.arg X v)

private lemma map_clearedProduct (p : Block k) (D : ℕ) (X : ℂ) (σ : RingAut ℂ) :
    σ (clearedProduct p D X) = clearedProduct p D (σ X) := by
  unfold clearedProduct
  rw [map_prod]
  refine Fintype.prod_equiv (Equiv.mulLeft (cyc p.m σ)) _ _ fun v => ?_
  simp only [map_mul, map_pow, map_ofNat, map_natCast, map_add, map_one, p.map_arg,
    Equiv.coe_mulLeft]

/-- Homogenizing in `D` and `D*X` both clears the denominator and keeps the
height of every monomial bounded by the same `k`th power. -/
private lemma clear_factor (p : Block k) (D : ℕ) (X : ℂ) (v : (ZMod p.m)ˣ) :
    (8 * (D : ℂ))^k * (1 + p.arg X v) = (8 * (D : ℂ))^k +
      ∑ i, ∑ j, (p.num i j : ℂ) * ((D : ℂ)^(k-i.val) * ((D : ℂ)*X)^i.val) *
        (principal p.m ^ v.val.val)^j.val := by
  rw [mul_add, mul_one, Block.arg, Block.eval]
  apply congrArg (_ + ·)
  rw [mul_pow, mul_comm ((8 : ℂ)^k), mul_assoc,
    mul_div_cancel₀ _ (pow_ne_zero k (by norm_num : (8 : ℂ) ≠ 0))]
  simp only [mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [mul_pow, ← mul_assoc ((D : ℂ)^(k-i.val)), ← pow_add,
    Nat.sub_add_cancel (Nat.le_of_lt_succ i.isLt)]
  ring

variable {K : Type} [Field K] [NumberField K] {x : K}

private lemma factor_bound (A : Budget.Data x) (p : Block k) (φ : K →+* ℂ)
    (v : (ZMod p.m)ˣ) :
    ‖(8 * (A.D : ℂ))^k * (1 + p.arg (φ x) v)‖ ≤ 2 * (8 * (A.H : ℝ))^k := by
  have hd : (A.D : ℝ) ≤ A.H := Nat.cast_le.mpr A.HD
  have hx : ‖(A.D : ℂ) * φ x‖ ≤ A.H := by
    simpa only [map_mul, map_natCast] using A.house φ
  have hb (i : Fin (k+1)) :
      ‖(A.D : ℂ)^(k-i.val) * ((A.D : ℂ)*φ x)^i.val‖ ≤ (A.H : ℝ)^k := by
    rw [norm_mul, norm_pow, norm_pow, Complex.norm_natCast]
    calc
      _ ≤ (A.H : ℝ)^(k-i.val) * (A.H : ℝ)^i.val := by gcongr
      _ = _ := by rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ i.isLt)]
  have mass : (∑ i, ∑ j, ((p.num i j).natAbs : ℝ)) ≤ 8^k := by
    have hk : 2 ≤ k := p.lo.trans p.hi
    exact_mod_cast (Nat.le_mul_of_pos_left _ (by positivity : 0 < 100 * k^3)).trans p.budget
  rw [clear_factor]
  calc
    _ ≤ (8 * (A.H : ℝ))^k + ∑ i, ∑ j, ((p.num i j).natAbs : ℝ) * (A.H : ℝ)^k := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_pow, norm_mul, Complex.norm_ofNat, Complex.norm_natCast]
        gcongr
      · refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
        refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
        rw [norm_mul, norm_mul, norm_pow, norm_pow, (principal_primitive p.m).norm'_eq_one
          (NeZero.ne _), one_pow, one_pow, mul_one, Complex.norm_intCast, Nat.cast_natAbs,
          Int.cast_abs]
        exact mul_le_mul_of_nonneg_left (hb i) (abs_nonneg _)
    _ ≤ (8 * (A.H : ℝ))^k + 8^k * (A.H : ℝ)^k := by
      simp only [← sum_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right mass (by positivity))
    _ = _ := by rw [← mul_pow, two_mul]

variable [Algebra K ℂ]

theorem Exclusion.normBound {A : Budget.Data x} {p : Block k} {e : 𝓞 K}
    (h : Exclusion A p e) : NormBound A p e := by
  have hn : (Algebra.norm ℤ e : ℂ) = ∏ φ : K →ₐ[ℚ] ℂ, φ (e : K) := by
    rw [← Algebra.norm_eq_prod_embeddings, ← Algebra.coe_norm_int, map_intCast]
  unfold NormBound
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_natAbs, Int.cast_abs, ← Complex.norm_intCast, hn, norm_prod]
  push_cast
  calc
    _ ≤ ∏ _φ : K →ₐ[ℚ] ℂ, (2 * (8 * (A.H : ℝ))^k)^Nat.totient p.m := by
      refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun φ _ => ?_
      obtain ⟨σ, hσ⟩ := exists_complex_aut_of_embedding φ.toRingHom
      change ‖φ.toRingHom (e : K)‖ ≤ _
      rw [← hσ, h.2]
      change ‖σ (clearedProduct p A.D (algebraMap K ℂ x))‖ ≤ _
      rw [map_clearedProduct, hσ, clearedProduct, norm_prod]
      calc
        _ ≤ ∏ _v : (ZMod p.m)ˣ, 2 * (8 * (A.H : ℝ))^k :=
          prod_le_prod₀ (fun _ _ => norm_nonneg _) fun v _ => factor_bound A p φ.toRingHom v
        _ = _ := by rw [prod_const, card_univ, ZMod.card_units_eq_totient]
    _ = _ := by rw [prod_const, card_univ, AlgHom.card, ← pow_mul, Nat.mul_comm (Nat.totient _)]

/-- The nonzero ground integer of §7.3, with one factor per primitive index
at each embedding of the ground field. -/
theorem exists_exclusion (hx : ‖algebraMap K ℂ x‖ < 1) (A : Budget.Data x) (p : Block k) :
    ∃ e : 𝓞 K, Exclusion A p e ∧ NormBound A p e := by
  let X := algebraMap K ℂ x
  have hθ : IsIntegral ℤ ((A.D : ℂ)*X) := by
    simpa only [X, map_mul, map_natCast] using map_isIntegral_int (algebraMap K ℂ) A.integral
  have hi : IsIntegral ℤ (clearedProduct p A.D X) := by
    refine IsIntegral.prod _ fun v _ => ?_
    rw [clear_factor]
    have h8 : IsIntegral ℤ (8 : ℂ) := by simpa using isIntegral_natCast (R := ℤ) (B := ℂ) 8
    have hd : IsIntegral ℤ (A.D : ℂ) := isIntegral_natCast _
    have hz : IsIntegral ℤ (principal p.m) := (principal_primitive p.m).isIntegral (NeZero.pos _)
    refine ((h8.mul hd).pow k).add (IsIntegral.sum _ fun i _ => IsIntegral.sum _ fun j _ => ?_)
    exact ((isIntegral_intCast _).mul ((hd.pow _).mul (hθ.pow _))).mul ((hz.pow _).pow _)
  have hm : clearedProduct p A.D X ∈ (⊥ : IntermediateField K ℂ) := by
    refine (mem_iff_fixed_complex _ hi.tower_top.isAlgebraic).mpr fun σ _ => ?_
    exact (map_clearedProduct p A.D X σ.toRingEquiv).trans
      (congrArg (clearedProduct p A.D) (σ.commutes x))
  obtain ⟨y, hy⟩ := IntermediateField.mem_bot.mp hm
  have hyi : IsIntegral ℤ y := isIntegral_algebraMap_iff.mp (by rw [hy]; exact hi)
  let e : 𝓞 K := ⟨y, hyi⟩
  have he : Exclusion A p e := by
    refine ⟨?_, hy⟩
    have hn : clearedProduct p A.D X ≠ 0 := prod_ne_zero_iff.mpr fun v _ =>
      mul_ne_zero (pow_ne_zero _ (mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr A.Dpos.ne')))
        (p.radicand_ne_zero hx v)
    intro h
    apply hn
    rw [← hy]
    change algebraMap K ℂ (e : K) = 0
    rw [h, RingOfIntegers.coe_eq_algebraMap, map_zero, map_zero]
  exact ⟨e, he, he.normBound⟩

end TorsionFields.Ground
