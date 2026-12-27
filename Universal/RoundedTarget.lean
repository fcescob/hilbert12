import Universal.Budget
import Universal.Reciprocal

/-! Simultaneous reciprocal targets and finite-level dyadic approximation. -/

noncomputable section
namespace TorsionFields.Budget
open Module NumberField Polynomial Finset
open scoped Classical ComplexConjugate

variable {K : Type} [Field K] {x : K} {m r T J a : ℕ}

/-- Interpolate reciprocal roots except at the large real embeddings. Nonreal
embeddings, regardless of size, can always use conjugate pairs of roots. -/
theorem target_of_scalable (hm : 0 < m) {U : K[X]} (hU : Scalable x m U) :
    Target x m U := by
  let c : (K →+* ℂ) × ℂ → (K →+* ℂ) × ℂ := fun p =>
    (ComplexEmbedding.conjugate p.1, conj p.2)
  let u : (K →+* ℂ) × ℂ → ℂ := fun p =>
    if p.2^m = 1 ∧ ¬(ComplexEmbedding.conjugate p.1 = p.1 ∧ 1 < ‖p.1 x‖)
    then U.eval₂ p.1 p.2 else 0
  have hc : Function.Involutive c := fun p =>
    Prod.ext (ComplexEmbedding.involutive_conjugate K p.1) (starRingEnd_self_apply p.2)
  have hu : ∀ p, u (c p) = conj (u p) := by
    rintro ⟨φ, t⟩
    have ht : (conj t)^m = 1 ↔ t^m = 1 := by
      rw [← map_pow, map_eq_one_iff _ (starRingEnd ℂ).injective]
    have he : ComplexEmbedding.conjugate (ComplexEmbedding.conjugate φ) =
        ComplexEmbedding.conjugate φ ↔ ComplexEmbedding.conjugate φ = φ := by
      rw [ComplexEmbedding.involutive_conjugate K φ, eq_comm]
    simp only [u, c, ht, he, ComplexEmbedding.conjugate_coe_eq, Complex.norm_conj]
    split
    · exact (U.hom_eval₂ φ (starRingEnd ℂ) t).symm
    · exact (map_zero _).symm
  have hreal : ∀ p, c p = p → 0 ≤ (u p).re := by
    intro p hp
    unfold u
    split
    · next h =>
      have hφ : ComplexEmbedding.conjugate p.1 = p.1 := congrArg Prod.fst hp
      have hx : ‖p.1 x‖ ≤ 1 := le_of_not_gt fun h' => h.2 ⟨hφ, h'⟩
      exact ((hU _ _ h.1).2 hx hφ (congrArg Prod.snd hp)).le
    · exact le_rfl
  obtain ⟨z, hz, hzpow⟩ := equivariant_roots c hc u hu hreal hm
  let f (φ : K →+* ℂ) (t : ℂ) := (z (φ, t))⁻¹
  refine ⟨fun i φ => inverseFourier (f φ) i, ?_, ?_⟩
  · intro i φ
    apply inverseFourier_conj
    intro t
    change (z (c (φ, t)))⁻¹ = conj (z (φ, t))⁻¹
    rw [hz, map_inv₀]
  · intro φ t ht
    rw [inverseFourier_eval hm _ ht]
    change U.eval₂ φ t * ((z (φ, t))⁻¹)^m = desired x φ
    rw [inv_pow, hzpow, desired]
    split
    · next h =>
      rw [show u (φ, t) = 0 from ite_eq_right (fun e => e.2 h), inv_zero, mul_zero]
    · next h =>
      rw [show u (φ, t) = U.eval₂ φ t from ite_eq_left ⟨ht, h⟩]
      exact mul_inv_cancel₀ (hU φ t ht).1

variable [NumberField K]

private lemma scale_le_Istar (A : Data x) (hm : 2 ≤ m) (hmr : m ≤ r)
    (ha : a ≤ A.denBound) : a*m ≤ A.Istar r := by
  have hd : 0 < finrank ℚ K := Module.finrank_pos
  unfold Data.Istar
  rw [pow_mul]
  refine Nat.mul_le_mul (ha.trans (Nat.le_self_pow (by omega) _)) ?_
  refine m.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) ?_)
  exact hmr.trans ((Nat.le_mul_of_pos_left r hd).trans (Nat.le_mul_of_pos_right _ (by omega)))

private lemma error_le_one (A : Data x) (hr : 0 < r) (h : Fits A r T J) :
    2*(r:ℝ)*A.eta r T J ≤ 1 := by
  have hd : 0 < finrank ℚ K := Module.finrank_pos
  have hJ : 1 ≤ (J:ℝ) := by exact_mod_cast (show 1 ≤ J from hr.trans_le h.order)
  have hC : 1 ≤ (A.Cstar r : ℝ) := by
    have hD := A.Dpos
    have hH := A.Htwo
    have hc : 0 < A.Cstar r := by unfold Data.Cstar Data.Cx; positivity
    exact_mod_cast Nat.succ_le_of_lt hc
  have hshift : 0 ≤ A.shift J := by
    have hρ : 0 < (A.ρ:ℝ) := by exact_mod_cast (lt_trans zero_lt_one A.rho)
    unfold Data.shift
    positivity
  have hη : 0 ≤ A.eta r T J := by unfold Data.eta; positivity
  calc
    _ = 2*(r:ℝ)*1*A.eta r T J := by rw [mul_one]
    _ ≤ 2*(r:ℝ)*A.Cstar r*A.eta r T J := by gcongr
    _ ≤ 1/(100*(J:ℝ)^3) := by
      refine le_trans ?_ h.error
      exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
    _ ≤ 1 := div_le_self zero_le_one (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hJ))

/-- In a perturbation of a point in the unit disk, each successive power
contributes at most twice the initial error while the total error is at most one. -/
private lemma pow_error {η : ℝ} {w z : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w-z‖ ≤ η)
    (k : ℕ) (hk : 2*(k:ℝ)*η ≤ 1) : ‖w^k-z^k‖ ≤ 2*(k:ℝ)*η := by
  have hη := (norm_nonneg _).trans hw
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : 2*(k:ℝ)*η ≤ 1 := le_trans (by gcongr; exact Nat.le_succ k) hk
    have he := ih hk'
    have hpow : ‖w^k‖ ≤ 2 := calc
      _ ≤ ‖w^k-z^k‖ + ‖z^k‖ := norm_le_norm_sub_add _ _
      _ ≤ 1 + 1 := add_le_add (he.trans hk') (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz)
      _ = _ := one_add_one_eq_two
    calc
      _ = ‖(w^k-z^k)*z + w^k*(w-z)‖ := by rw [pow_succ, pow_succ]; congr 1; ring
      _ ≤ ‖(w^k-z^k)*z‖ + ‖w^k*(w-z)‖ := norm_add_le _ _
      _ ≤ 2*(k:ℝ)*η*1 + 2*η := by rw [norm_mul, norm_mul]; gcongr
      _ = _ := by push_cast; ring

-- Absorb an m-th root of the multiplier into the two values. Both possible
-- targets (zero and one) then use the same perturbation estimate.
private lemma scaled_pow_error (hm : 0 < m) (hmr : m ≤ r) {u S Z d : ℂ} {B η : ℝ}
    (hB : 0 ≤ B) (hu : ‖u‖ ≤ B^m) (hs : u*S^m = d) (hd : ‖d‖ ≤ 1)
    (he : B*‖Z-S‖ ≤ η) (hη : 2*(r:ℝ)*η ≤ 1) : ‖u*Z^m-d‖ ≤ 2*(r:ℝ)*η := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq u hm
  have hb : ‖z‖ ≤ B := (pow_le_pow_iff_left₀ (norm_nonneg _) hB hm.ne').mp (by
    rwa [← norm_pow, hz])
  have hS : ‖z*S‖ ≤ 1 := (pow_le_pow_iff_left₀ (norm_nonneg _) zero_le_one hm.ne').mp (by
    rwa [one_pow, ← norm_pow, mul_pow, hz, hs])
  have hZ : ‖z*Z-z*S‖ ≤ η := by
    rw [← mul_sub, norm_mul]
    exact (mul_le_mul_of_nonneg_right hb (norm_nonneg _)).trans he
  have hmr' : 2*(m:ℝ)*η ≤ 2*(r:ℝ)*η := by
    have := (norm_nonneg _).trans hZ
    gcongr
  have h := (pow_error hS hZ m (hmr'.trans hη)).trans hmr'
  rwa [mul_pow, mul_pow, hz, hs] at h

private lemma evaluation_error (A : Data x) (hm : 0 < m) (hmr : m ≤ r)
    {t : ℂ} (ht : t^m = 1) (w v : Fin m → ℂ)
    (he : ∀ i, ‖w i-v i‖ ≤ (finrank ℚ K : ℝ) * (A.H:ℝ)^(finrank ℚ K-1) / 2^(3*J/m)) :
    (A.Bstar r T : ℝ) * ‖(∑ i, w i * t^i.val) - ∑ i, v i * t^i.val‖ ≤ A.eta r T J := by
  have ht' := Complex.norm_eq_one_of_pow_eq_one ht hm.ne'
  have hdiv : 3*J/r ≤ 3*J/m := (Nat.le_div_iff_mul_le hm).mpr
    ((Nat.mul_le_mul_left _ hmr).trans (Nat.div_mul_le_self _ _))
  let E := (finrank ℚ K : ℝ) * (A.H:ℝ)^(finrank ℚ K-1) / 2^(3*J/m)
  calc
    _ ≤ (A.Bstar r T : ℝ) * (∑ _ : Fin m, E) := by
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      rw [← sum_sub_distrib]
      refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
      rw [← sub_mul, norm_mul, norm_pow, ht', one_pow, mul_one]
      exact he i
    _ = (A.Bstar r T : ℝ) * finrank ℚ K * m * (A.H:ℝ)^(finrank ℚ K-1) / 2^(3*J/m) := by
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, E]
      ring
    _ ≤ _ := by unfold Data.eta; gcongr; norm_num

/-- Round the reciprocal Fourier coefficients after clearing the denominator
and compensating for the unnormalized transform in the packet. -/
theorem rounded_of_one_coordinate [Algebra K ℂ] (A : Data x) (p : Packet x r T)
    (hT : 0 < T) (hfit : Fits A r T J) (ha : 0 < a) (ha' : a ≤ A.denBound)
    (hround : OneCoordinate A p.m J) : ∃ V : K[X], Rounded A p J a V := by
  have hm : 0 < p.m := NeZero.pos _
  have hr := hm.trans_le p.hi
  have hI := scale_le_Istar A p.lo p.hi ha'
  have hB : 0 < A.Bstar r T := Nat.mul_pos (Nat.mul_pos ((Nat.mul_pos ha hm).trans_le hI) hr) hT
  let U := C (((a*p.m : ℕ):K)^p.m / p.m) * p.U
  let c := ((a*p.m : ℕ):ℝ)^p.m / p.m
  have hc : 0 < c := by unfold c; positivity
  have he (φ : K →+* ℂ) (t : ℂ) : U.eval₂ φ t = (c:ℂ) * p.U.eval₂ φ t := by
    simp only [U, c, eval₂_mul, eval₂_C, map_div₀, map_pow, map_natCast,
      Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast]
  have hU : Scalable x p.m U := by
    intro φ t ht
    obtain ⟨hn, hs⟩ := p.admitSigns φ t ht
    rw [he]
    refine ⟨mul_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne') hn, ?_⟩
    intro hx hφ ht'
    rw [Complex.re_ofReal_mul]
    exact mul_pos hc (hs hx hφ ht')
  obtain ⟨v, hconj, hv⟩ := target_of_scalable hm hU
  choose w hw herr using fun i => hround (v i) (hconj i)
  let V := ∑ i : Fin p.m, C (w i) * X^i.val
  refine ⟨V, ?_, ?_⟩
  · intro j
    unfold V
    rw [finsetSum_coeff, mul_sum]
    refine IsIntegral.sum _ fun i _ => ?_
    rw [coeff_C_mul_X_pow]
    split
    · exact hw i
    · rw [mul_zero]; exact isIntegral_zero
  · intro φ t ht
    have hu : ‖U.eval₂ φ t‖ ≤ (A.Bstar r T : ℝ)^p.m := by
      rw [he, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le]
      calc
        _ ≤ c * (p.m * ((r:ℝ)*T)^p.m) := mul_le_mul_of_nonneg_left (p.bound _ _ ht) hc.le
        _ = (((a*p.m : ℕ):ℝ) * (r*T))^p.m := by
          unfold c
          rw [← mul_assoc, div_mul_cancel₀ _ (by positivity), ← mul_pow]
        _ ≤ _ := by
          rw [Data.Bstar, Nat.mul_assoc (A.Istar r), Nat.cast_mul (A.Istar r), Nat.cast_mul r]
          gcongr
    have hd : ‖desired x φ‖ ≤ 1 := by unfold desired; split <;> simp
    have hv' : (A.Bstar r T : ℝ) * ‖V.eval₂ φ t - ∑ i, v i φ * t^i.val‖ ≤ A.eta r T J := by
      simp only [V, eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_X_pow]
      exact evaluation_error A hm p.hi ht (fun i => φ (w i)) (fun i => v i φ) (fun i => herr i φ)
    have h := scaled_pow_error hm p.hi (by positivity) hu (hv φ t ht) hd hv'
      (error_le_one A hr hfit)
    simpa only [U, eval₂_mul, eval₂_C, map_div₀, map_pow, map_natCast] using h

end TorsionFields.Budget
