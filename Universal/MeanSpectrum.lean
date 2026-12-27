import Universal.Spectrum

/-! Section 5: averaging over primitive arguments leaves a positive scalar at
    each active level. The character expansion keeps repeated words separate. -/

noncomputable section
namespace TorsionFields
open Finset Complex
open scoped Classical

/-- On the unit circle the Laurent product is the real product of squared chords. -/
theorem W_eq_torsionSeparation {q : ℂ} (hq : ‖q‖ = 1) (k : ℕ) :
    W q k = (Hilbert12.TorsionSeparation.W q k : ℂ) := by
  rw [W, Hilbert12.TorsionSeparation.W, ofReal_prod]
  refine prod_congr rfl fun j _ => ?_
  have h : ‖q ^ j‖ = 1 := by rw [norm_pow, hq, one_pow]
  rw [Complex.sq_norm, ← mul_conj, map_sub, map_one, inv_eq_conj h]

/-- The constant part of the mean, including the linear cyclotomic term. -/
def primitiveConstant (n : ℕ) [NeZero n] : ℝ :=
  (∑ u : (ZMod n)ˣ, (2 + principal n ^ u.val.val)).re / Fintype.card (ZMod n)ˣ

/-- The primitive mean of the level factor, before multiplication by `d k`. -/
def primitiveWeight (n : ℕ) [NeZero n] (k : ℕ) : ℝ :=
  (∑ u : (ZMod n)ˣ, Hilbert12.TorsionSeparation.W (principal n ^ u.val.val) k) /
    Fintype.card (ZMod n)ˣ

variable {n : ℕ} [NeZero n]

theorem primitiveConstant_eq (n : ℕ) [NeZero n] :
    (primitiveConstant n : ℂ) = (∑ u : (ZMod n)ˣ, (2 + principal n ^ u.val.val)) /
      (Fintype.card (ZMod n)ˣ : ℂ) := by
  rw [primitiveConstant, ofReal_div, ofReal_natCast]
  congr 1
  apply conj_eq_iff_re.mp
  change (starRingAut : RingAut ℂ) (∑ u : (ZMod n)ˣ, (2 + principal n ^ u.val.val)) = _
  rw [map_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft (cyc n starRingAut)) _ _ fun u => ?_
  rw [map_add, map_ofNat, cyc_pow _ (principal_primitive n).pow_eq_one]
  rfl

theorem one_le_primitiveConstant (n : ℕ) [NeZero n] : 1 ≤ primitiveConstant n := by
  rw [primitiveConstant, le_div_iff₀ (by positivity), one_mul, re_sum]
  calc
    _ = ∑ _u : (ZMod n)ˣ, (1 : ℝ) := by simp
    _ ≤ _ := by
      refine sum_le_sum fun u _ => ?_
      have h := (abs_le.mp (abs_re_le_norm (principal n ^ u.val.val))).1
      rw [norm_pow, (principal_primitive n).norm'_eq_one (NeZero.ne _), one_pow] at h
      rw [add_re, re_ofNat]
      linarith

theorem primitiveConstant_pos (n : ℕ) [NeZero n] : 0 < primitiveConstant n :=
  zero_lt_one.trans_le (one_le_primitiveConstant n)

theorem primitiveWeight_eq (n : ℕ) [NeZero n] (k : ℕ) :
    (primitiveWeight n k : ℂ) = (∑ u : (ZMod n)ˣ, W (principal n ^ u.val.val) k) /
      (Fintype.card (ZMod n)ˣ : ℂ) := by
  rw [primitiveWeight, ofReal_div, ofReal_natCast, ofReal_sum]
  congr 1
  refine sum_congr rfl fun u _ => (W_eq_torsionSeparation ?_ k).symm
  rw [norm_pow, (principal_primitive n).norm'_eq_one (NeZero.ne _), one_pow]

theorem primitiveWeight_pos {k : ℕ} (hk : k ≤ n) : 0 < primitiveWeight n k := by
  refine div_pos (sum_pos (fun u _ => ?_) univ_nonempty) (by positivity)
  have hp := (principal_primitive n).pow_of_coprime _ (ZMod.val_coe_unit_coprime u)
  exact lt_of_le_of_ne (Hilbert12.TorsionSeparation.W_nonneg _ _)
    (Hilbert12.TorsionSeparation.W_ne_zero_of_primitive hp hk).symm

variable {K : Type} [Field K] [Algebra K ℂ] {x : K}
  {L : IntermediateField K ℂ} [Normal K L] {R : Type} [CommGroup R]

namespace Model
variable (M : Model x L n R)

/-- Multiplication by `M.power g` only permutes the primitive arguments. -/
theorem avg_expansion (g : R) :
    M.avg g = (primitiveConstant n : ℂ) + ∑ k : Levels n,
      (↑(d k.val * primitiveWeight n k.val) : ℂ) *
        ∑ a : Word k.val, weight (algebraMap K ℂ x) a * M.modeAt k a g := by
  let f (u : (ZMod n)ˣ) := 2 + principal n ^ u.val.val + ∑ k : Levels n,
    (d k.val : ℂ) * W (principal n ^ u.val.val) k.val *
      ∑ a : Word k.val, weight (algebraMap K ℂ x) a * M.modeAt k a g
  have hs : (∑ u, M.eval u g) = ∑ u, f u :=
    Fintype.sum_equiv (Equiv.mulLeft (M.power g)) _ _ fun _ => rfl
  rw [avg, hs]
  dsimp only [f]
  rw [sum_add_distrib, add_div, primitiveConstant_eq]
  congr 1
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_mul, ← mul_sum, ofReal_mul, primitiveWeight_eq, mul_div_right_comm, mul_div_assoc]

/-- `none` is the constant; every other label records a literal word and its level. -/
abbrev AvgLabel (n : ℕ) := Option (Σ k : Levels n, Word k.val)

def avgMode : AvgLabel n → R →* ℂ
  | none => 1
  | some ⟨k, a⟩ => M.modeAt k a

def avgWeight (X : ℂ) : AvgLabel n → ℂ
  | none => primitiveConstant n
  | some ⟨k, a⟩ => (↑(d k.val * primitiveWeight n k.val) : ℂ) * weight X a

theorem avgWeight_pos {X : ℂ} (hx : ‖X‖ < 1) (i : AvgLabel n) : 0 < l (avgWeight X i) := by
  rcases i with _ | ⟨k, a⟩
  · simpa [avgWeight, l] using primitiveConstant_pos n
  obtain ⟨hlo, hhi⟩ := mem_Icc.mp k.property
  have hd := Hilbert12.TorsionSeparation.factorialCoeff_decay.pos _ hlo
  have hp := mul_pos (mul_pos hd (primitiveWeight_pos hhi)) (weight_pos hlo hx a)
  simpa only [avgWeight, l, re_ofReal_mul, im_ofReal_mul, mul_add] using hp

theorem avg_expansion_labels (g : R) :
    M.avg g = ∑ i : AvgLabel n, avgWeight (algebraMap K ℂ x) i * M.avgMode i g := by
  rw [avg_expansion, Fintype.sum_option, Fintype.sum_sigma]
  simp only [avgWeight, avgMode, MonoidHom.one_apply, mul_one, mul_sum, mul_assoc]

variable [Fintype R]

/-- The normalized Fourier coefficient collects all labels with the given character. -/
theorem coeff_avg (ψ : R →* ℂ) :
    coeff M.avg ψ = ∑ i : AvgLabel n with M.avgMode i = ψ, avgWeight (algebraMap K ℂ x) i := by
  change Hilbert12.resolvent M.avg ψ / (Fintype.card R : ℂ) = _
  rw [Hilbert12.resolvent_expansion M.avg_expansion_labels,
    mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  refine sum_congr ?_ fun _ _ => rfl
  ext i
  simp

theorem coeff_avg_pos_of_label (hx : ‖algebraMap K ℂ x‖ < 1) (i : AvgLabel n) :
    0 < l (coeff M.avg (M.avgMode i)) := by
  rw [coeff_avg, l, re_sum, im_sum, ← sum_add_distrib]
  exact sum_pos (fun j _ => avgWeight_pos hx j) ⟨i, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩

theorem coeff_avg_one_pos (hx : ‖algebraMap K ℂ x‖ < 1) : 0 < l (coeff M.avg 1) :=
  M.coeff_avg_pos_of_label hx none

theorem coeff_avg_modeAt_pos (hx : ‖algebraMap K ℂ x‖ < 1) (k : Levels n) (u : Word k.val) :
    0 < l (coeff M.avg (M.modeAt k u)) :=
  M.coeff_avg_pos_of_label hx (some ⟨k, u⟩)

theorem coeff_avg_pos_of_occurs (hx : ‖algebraMap K ℂ x‖ < 1) (χ : Gal(L/K) →* ℂ)
    (hχ : ∃ k, 2 ≤ k ∧ k ≤ n ∧ Occurs x k (fun σ => χ (σ.restrictNormal L))) :
    0 < l (coeff M.avg (χ.comp M.res)) := by
  obtain ⟨j, hj, hjn, u, hu⟩ := hχ
  let k : Levels n := ⟨j, mem_Icc.mpr ⟨hj, hjn⟩⟩
  have he : χ.comp M.res = M.modeAt k u := by
    apply MonoidHom.ext
    intro g
    obtain ⟨σ, rfl⟩ := M.onto g
    rw [MonoidHom.comp_apply, M.res_read, M.mode_read]
    exact hu σ
  rw [he]
  exact M.coeff_avg_modeAt_pos hx k u

/-- The stabilizer is the intersection of the active kernels, without a coverage assumption. -/
theorem avg_stabilizer (hx : ‖algebraMap K ℂ x‖ < 1) (a : R) :
    (∀ g, M.avg (g * a) = M.avg g) ↔ ∀ (k : Levels n) (u : Word k.val), M.modeAt k u a = 1 := by
  rw [Hilbert12.stabilizer_expansion M.avg_expansion_labels (avgWeight_pos hx)]
  constructor
  · exact fun h k u => h (some ⟨k, u⟩)
  · rintro h (_ | ⟨k, u⟩)
    · rfl
    · exact h k u

end Model
end TorsionFields
