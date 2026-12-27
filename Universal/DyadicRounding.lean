import Universal.Grid

noncomputable section
namespace TorsionFields
open Filter Polynomial NumberField
open scoped Classical Topology

variable {K : Type} [Field K] [NumberField K]

private lemma clearPolynomial (U : K[X]) :
    ∃ A : ℕ, 0 < A ∧ C (A : K) * U ∈ lifts (algebraMap (𝓞 K) K) := by
  let d := fun j => Algebra.natDenominator (U.coeff j)
  refine ⟨∏ j ∈ U.support, d j, Finset.prod_pos ?_, (lifts_iff_coeff_lifts _).2 ?_⟩
  · intro j _
    have h : IsAlgebraic ℤ (U.coeff j) :=
      (IsFractionRing.isAlgebraic_iff ℤ ℚ K).2 (Algebra.IsAlgebraic.isAlgebraic _)
    exact Nat.pos_of_ne_zero h.natDenominator_ne_zero
  · intro j
    rw [coeff_C_mul, ← nsmul_eq_mul]
    by_cases hj : j ∈ U.support
    · exact ⟨⟨_, Algebra.natDenominator_dvd_iff.mp (Finset.dvd_prod_of_mem d hj)⟩, rfl⟩
    · rw [notMem_support_iff.mp hj, smul_zero]
      exact ⟨0, map_zero _⟩

-- Compare k with m times the next integer above the dyadic exponent.
private lemma dyadic_rate {m : ℕ} (hm : 0 < m) :
    Tendsto (fun k : ℕ => (k : ℝ)^4 / 2^(3*k/m)) atTop (𝓝 0) := by
  let n := fun k : ℕ => 3*k/m + 1
  have hn : Tendsto n atTop atTop := by
    refine tendsto_atTop_mono ?_ (Nat.tendsto_div_const_atTop hm.ne')
    intro k
    exact (Nat.div_le_div_right (by omega : k ≤ 3*k)).trans (Nat.le_succ _)
  have h := ((tendsto_pow_const_div_const_pow_of_one_lt 4 (by norm_num : (1:ℝ) < 2)).comp
    hn).const_mul (2 * (m:ℝ)^4)
  rw [mul_zero] at h
  refine squeeze_zero (fun k => by positivity) (fun k => ?_) h
  have hk : k ≤ m * n k := (show k ≤ 3*k by omega).trans (Nat.lt_mul_div_succ (3*k) hm).le
  calc
    _ ≤ ((m:ℝ) * n k)^4 / 2^(3*k/m) := by gcongr; exact_mod_cast hk
    _ = 2 * (m:ℝ)^4 * ((n k : ℝ)^4 / 2^(n k)) := by
      rw [show (2:ℝ)^(n k) = 2^(3*k/m) * 2 from pow_succ _ _]
      ring

private lemma rapid_rescale {m N : ℕ} (hm : 0 < m) (hN : 0 < N)
    {z : ℕ → ℂ} {a : ℂ} {B : ℝ}
    (hz : ∀ k, ‖z k - (2:ℂ)^(3*k/m) / N * a‖ ≤ B) :
    Rapid (fun k => (N:ℂ) / 2^(3*k/m) * z k) a := by
  have h := (dyadic_rate hm).mul_const ((N:ℝ) * B)
  rw [zero_mul] at h
  refine squeeze_zero_norm (fun k => ?_) h
  have he : (N:ℂ) / 2^(3*k/m) * z k - a =
      (N:ℂ) / 2^(3*k/m) * (z k - 2^(3*k/m) / N * a) := by
    rw [mul_sub, ← mul_assoc, div_mul_div_cancel₀ (pow_ne_zero _ (by norm_num : (2:ℂ) ≠ 0)),
      div_self (Nat.cast_ne_zero.mpr hN.ne' : (N:ℂ) ≠ 0), one_mul]
  rw [he, norm_mul, norm_mul, norm_pow, Complex.norm_natCast, norm_div,
    Complex.norm_natCast, norm_pow, Complex.norm_ofNat]
  calc
    _ ≤ (k:ℝ)^4 * ((N:ℝ) / 2^(3*k/m) * B) := by gcongr; exact hz k
    _ = _ := by ring

private lemma rapid_poly {m : ℕ} {z : Fin m → ℕ → ℂ} {a : Fin m → ℂ} (t : ℂ)
    (hz : ∀ i, Rapid (z i) (a i)) :
    Rapid (fun k => ∑ i, z i k * t^i.val) (∑ i, a i * t^i.val) := by
  unfold Rapid at hz ⊢
  have h := tendsto_finsetSum Finset.univ (fun i _ => (hz i).mul_const (t^i.val))
  simp only [zero_mul, Finset.sum_const_zero] at h
  refine h.congr (fun k => ?_)
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

private lemma rapid_adjust {z : ℕ → ℂ} {a : ℂ} (hz : Rapid z a) (c : ℂ) (m : ℕ) :
    Rapid (fun k => c * z k ^ m - 1) (c * a ^ m - 1) := by
  unfold Rapid at hz ⊢
  have ht : Tendsto z atTop (𝓝 a) := by
    rw [← tendsto_sub_nhds_zero_iff]
    refine squeeze_zero_norm' ?_ (tendsto_zero_iff_norm_tendsto_zero.mp hz)
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [norm_mul, norm_pow, Complex.norm_natCast]
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (by exact_mod_cast hk))
  have hg := tendsto_finsetSum (Finset.range m)
    (fun i _ => (ht.pow i).mul_const (a^(m-1-i)))
  have h := (hg.mul hz).const_mul c
  rw [mul_zero, mul_zero] at h
  refine h.congr (fun k => ?_)
  rw [sub_sub_sub_cancel_right, ← mul_sub, ← geom_sum₂_mul]
  ring

-- The remainder 3k % m supplies precisely the power of two left over after
-- clearing the m-th power. One factor A clears U and one factor D is reserved.
private lemma dyadic_identity {D A m : ℕ} (hm : 2 ≤ m) (k : ℕ) (U W : K[X]) :
    C ((8:K)^k) * (U * (C ((↑(D*A):K) / 2^(3*k/m)) * W)^m) =
      C (D:K) * (C (↑(2^(3*k%m) * (D*A)^(m-1) : ℕ) : K) * (C (A:K) * U) * W^m) := by
  have h8 : (8:K)^k = 2^(3*k%m) * (2^(3*k/m))^m := by
    rw [← pow_mul, Nat.mul_comm (3*k/m), ← pow_add, Nat.mod_add_div, pow_mul]
    norm_num
  have hs : (8:K)^k * ((↑(D*A):K) / 2^(3*k/m))^m =
      (D:K) * ↑(2^(3*k%m) * (D*A)^(m-1) : ℕ) * A := by
    have hn : ((2:K)^(3*k/m))^m ≠ 0 := pow_ne_zero m (pow_ne_zero _ (by norm_num))
    rw [h8, div_pow, mul_assoc, mul_div_cancel₀ _ hn]
    have he := pow_succ (↑(D*A):K) (m-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at he
    rw [he]
    push_cast
    ring
  calc
    _ = C ((8:K)^k * ((↑(D*A):K) / 2^(3*k/m))^m) * (U * W^m) := by
      rw [mul_pow, map_mul, ← map_pow]
      ring
    _ = _ := by rw [hs, map_mul, map_mul]; ring

theorem adjusted_of_table {x : K} {m : ℕ} (hm : 2 ≤ m) {U : K[X]} {D : ℕ} (hD : 0 < D)
    (ht : ReciprocalTable x m U)
    (rounding : ∀ z : (K →+* ℂ) → ℂ,
      (∀ φ, z (ComplexEmbedding.conjugate φ) = starRingEnd ℂ (z φ)) →
        ∃ y : K, IsIntegral ℤ y ∧ ∀ φ : K →+* ℂ,
          ‖φ y - z φ‖ ≤ Module.finrank ℚ K * √|(NumberField.discr K : ℝ)| / 2) :
    Adjusted x m U D := by
  obtain ⟨v, hv, hrec⟩ := ht
  obtain ⟨A, hA, hU⟩ := clearPolynomial U
  let N := D * A
  have hN : 0 < N := Nat.mul_pos hD hA
  choose Y hY herr using fun (k : ℕ) (i : Fin m) =>
    rounding (fun φ => (2:ℂ)^(3*k/m) / N * v i φ) (by intro φ; simp [hv, map_ofNat])
  let W := fun k => ∑ i : Fin m, C (Y k i) * X^i.val
  let V := fun k => C ((N:K) / 2^(3*k/m)) * W k
  let P := fun k => C (↑(2^(3*k%m) * N^(m-1) : ℕ) : K) * (C (A:K) * U) * (W k)^m
  refine ⟨V, P, ?_, fun k => dyadic_identity hm k U (W k), ?_⟩
  · intro k j
    let L := lifts (algebraMap (𝓞 K) K)
    have hw : W k ∈ L := L.sum_mem fun i _ =>
      L.mul_mem (C'_mem_lifts ⟨⟨_, hY k i⟩, rfl⟩) (L.pow_mem (X_mem_lifts _) _)
    have hp : P k ∈ L := L.mul_mem (L.mul_mem
      (C'_mem_lifts ⟨↑(2^(3*k%m) * N^(m-1) : ℕ), map_natCast _ _⟩) hU) (L.pow_mem hw m)
    obtain ⟨b, hb⟩ := (lifts_iff_coeff_lifts _).mp hp j
    rw [← hb]
    exact RingOfIntegers.isIntegral_coe b
  · intro φ t ht
    refine ⟨U.eval₂ φ t * (∑ i, v i φ * t^i.val)^m - 1,
      fun hx => sub_eq_zero.mpr (hrec φ t ht hx), ?_⟩
    apply rapid_adjust
    have hi (i : Fin m) : Rapid (fun k => (N:ℂ) / 2^(3*k/m) * φ (Y k i)) (v i φ) :=
      rapid_rescale (by omega : 0 < m) hN (fun k => herr k i φ)
    simpa only [V, W, eval₂_mul, eval₂_C, map_div₀, map_pow, map_natCast, map_ofNat,
      eval₂_finsetSum, eval₂_X_pow, Finset.mul_sum, mul_assoc] using rapid_poly t hi

end TorsionFields
