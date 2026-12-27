import Research.Geometry.RankData
import Research.Geometry.RankLowDet

/-! A determinant bound from principal local generators, using truncated binomial
expansions modulo `p ^ M` and continuity. -/

namespace TorsionFields.Geometry.RankTest

variable {n r k L S p : ℕ} [Fact p.Prime]

private theorem truncated_binomial {R : Type*} [CommRing R] (x : R) (d M : ℕ)
    (hx : (x - 1) ^ M = 0) :
    x ^ d = ∑ a : Fin M, (d.choose a.val : R) * (x - 1) ^ a.val := by
  rw [Fin.sum_univ_eq_sum_range (fun a => (d.choose a : R) * (x - 1) ^ a)]
  conv_lhs => rw [← sub_add_cancel x 1, add_pow]
  simp only [one_pow, mul_one, mul_comm ((x - 1) ^ _) (Nat.cast _ : R)]
  rcases le_total (d + 1) M with h | h
  · apply Finset.sum_subset (Finset.range_mono h)
    intro a _ ha
    rw [Finset.mem_range, not_lt] at ha
    rw [Nat.choose_eq_zero_of_lt ha, Nat.cast_zero, zero_mul]
  · symm
    apply Finset.sum_subset (Finset.range_mono h)
    intro a _ ha
    rw [Finset.mem_range, not_lt] at ha
    rw [pow_eq_zero_of_le ha hx, mul_zero]

section Congruences
variable {A : Type*} [CommRing A] (P : A)

private theorem principal_mon (g : Fin k → Fin n → A) (hg : ∀ i j, P ∣ g i j - 1)
    (i : Fin k) (b : Box n L) : P ∣ mon (g i) b - 1 := by
  let q := Ideal.Quotient.mk (Ideal.span {P})
  have he (j : Fin n) : q (g i j) = q 1 :=
    Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr (hg i j))
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq.mp
  change q (mon (g i) b) = q 1
  simp only [mon, map_prod, map_pow, he, map_one, one_pow, Finset.prod_const_one]

/-- The coefficients depend on the exponents `d`, and the `M ^ k` rows on the
right depend only on the generators. -/
private theorem word_row_congruence (g : Fin k → Fin n → A) (hg : ∀ i j, P ∣ g i j - 1)
    (M : ℕ) (d : Fin k → ℕ) (b : Box n L) :
    P ^ M ∣ (∏ i, mon (g i) b ^ d i) -
      ∑ a : Box k M, (∏ i, ((d i).choose (a i).val : A)) *
        ∏ i, (mon (g i) b - 1) ^ (a i).val := by
  let q := Ideal.Quotient.mk (Ideal.span {P ^ M})
  have hn (i : Fin k) : (q (mon (g i) b) - 1) ^ M = 0 := by
    rw [← map_one q, ← map_sub, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton.mpr (pow_dvd_pow_of_dvd (principal_mon P g hg i b) M)
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq.mp
  change q _ = q _
  simp only [map_prod, map_pow, map_sum, map_mul, map_natCast, map_sub, map_one]
  conv_lhs =>
    arg 2
    ext i
    rw [truncated_binomial _ _ _ (hn i)]
  rw [Fintype.prod_sum (κ := fun _ : Fin k => Fin M)]
  simp only [Finset.prod_mul_distrib]

private theorem mon_word_eq_prod {R : Type*} [CommMonoid R] (y : Fin r → Fin n → R)
    (d : Fin r → ℕ) (b : Box n L) : mon (word y d) b = ∏ i, mon (y i) b ^ d i := by
  simp only [mon, word, ← Finset.prod_pow]
  rw [Finset.prod_comm]
  exact Finset.prod_congr rfl fun _ _ => Finset.prod_congr rfl fun _ _ => pow_right_comm _ _ _

theorem pow_dvd_det_words (g : Fin k → Fin n → A) (hg : ∀ i j, P ∣ g i j - 1)
    (w : Fin r → Fin k → ℕ) (M : ℕ) (u : Box n L → Box r S) :
    P ^ (M * (L ^ n - M ^ k)) ∣ (minor (fun j => word g (w j)) u).det := by
  let d (a : Box n L) (i : Fin k) := ∑ j, w j i * (u a j).val
  rw [pow_mul, ← card_box n L, ← card_box k M]
  refine pow_dvd_det_of_rows _ _
    (fun a (e : Box k M) => ∏ i, ((d a i).choose (e i).val : A))
    (fun e b => ∏ i, (mon (g i) b - 1) ^ (e i).val) ?_
  intro a b
  simp only [minor_apply, boxPoint, mon_word_eq_prod, ← Finset.prod_pow, ← pow_mul]
  rw [Finset.prod_comm]
  simp only [Finset.prod_pow_eq_pow_sum]
  exact word_row_congruence P g hg M (d a) b

end Congruences

private theorem norm_det_generated (g : Fin k → Fin n → ℤ_[p]) (hg : Principal g)
    (y : Fin r → Fin n → ℤ_[p]) (hy : ∀ i, y i ∈ generated g)
    (M : ℕ) (u : Box n L → Box r S) :
    ‖(minor y u).det‖ ≤ (p : ℝ)⁻¹ ^ (M * (L ^ n - M ^ k)) := by
  have hcont : Continuous fun z : Fin r → Fin n → ℤ_[p] => ‖(minor z u).det‖ := by
    simp only [Matrix.det_apply', minor_apply, mon, boxPoint, word]
    fun_prop
  have hmem : y ∈ closure (Set.univ.pi (fun _ : Fin r => Set.range (word g))) := by
    rw [closure_pi_set]
    exact fun i _ => hy i
  refine closure_minimal ?_ (isClosed_le hcont (continuous_const (y :=
    (p : ℝ)⁻¹ ^ (M * (L ^ n - M ^ k))))) hmem
  intro z hz
  choose w hw using (fun i => hz i (Set.mem_univ _))
  change ‖(minor z u).det‖ ≤ _
  rw [← funext hw, inv_pow, ← zpow_natCast, ← zpow_neg,
    PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]
  exact pow_dvd_det_words (p : ℤ_[p]) g hg w M u

/-- A rank bound on the local generators forces a large power of `p` in every
interpolation minor. This holds at every precision, including `M = 0`. -/
theorem minor_low {D : Type*} [Field D] {ι : D →+* ℚ_[p]} {x : Fin r → Fin n → D}
    (h : InRank ι x k) (M : ℕ) (u : Box n L → Box r S) :
    ‖ι (minor x u).det‖ ≤ (p : ℝ)⁻¹ ^ (M * (L ^ n - M ^ k)) := by
  obtain ⟨g, y, hg, hxy, hy⟩ := h
  have he : ι (minor x u).det = PadicInt.Coe.ringHom (minor y u).det := by
    rw [RingHom.map_det, RingHom.map_det]
    congr 1
    apply Matrix.ext
    intro a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, minor_apply, mon, boxPoint,
      word, map_prod, map_pow, hxy]
    rfl
  rw [he]
  exact norm_det_generated g hg y hy M u

#print axioms minor_low

end TorsionFields.Geometry.RankTest
