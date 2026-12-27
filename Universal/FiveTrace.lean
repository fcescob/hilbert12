import Universal.FiveCard
import Universal.Projection

noncomputable section
namespace TorsionFields.Five
open Finset Complex
open scoped Classical

lemma W_of_primitive_five {q : ℂ} (hq : IsPrimitiveRoot q 5) : W q 5 = 25 := by
  obtain ⟨u, rfl⟩ := unit_exponent hq
  obtain ⟨σ, rfl⟩ := cyc_surjective 5 u
  rw [← cyc_spec σ (principal_primitive 5).pow_eq_one, ← map_W, W_principal_five, map_ofNat]

private lemma l_add (z w : ℂ) : l (z + w) = l z + l w := by
  simp only [l, add_re, add_im]
  ring

private abbrev lastLevel : Levels 5 := ⟨5, by decide⟩

private def lower (q i : ℂ) : ℂ :=
  2 + q + ∑ k ∈ univ.erase lastLevel, (d k.val : ℂ) * W q k.val * (1 + i)

private lemma lower_pos {q i : ℂ} (hq : ‖q‖ = 1) (hi : 0 ≤ l (1 + i)) :
    0 < l (lower q i) := by
  rw [lower, l_add]
  refine add_pos_of_pos_of_nonneg ?_ ?_
  · have hs := Complex.sq_norm q
    rw [hq, normSq_apply] at hs
    simp only [l, add_re, add_im, re_ofNat, im_ofNat]
    nlinarith [sq_nonneg (q.re + 1), sq_nonneg (q.im + 1)]
  · rw [l, re_sum, im_sum, ← sum_add_distrib]
    refine sum_nonneg fun k _ => ?_
    rw [W_unit hq, ← ofReal_mul, re_ofReal_mul, im_ofReal_mul, ← mul_add]
    have hd : 0 < d k.val :=
      Hilbert12.TorsionSeparation.factorialCoeff_decay.pos _ (mem_Icc.mp k.property).1
    exact mul_nonneg (mul_nonneg hd.le (Hilbert12.TorsionSeparation.W_nonneg _ _)) hi

variable {K' : Type} [Field K'] [Algebra K' ℂ]

private lemma fourth_fixes (τ : Gal(ℂ/K')) :
    (τ ^ 4) (principal 5) = principal 5 ∧ (τ ^ 4) I = I := by
  have hc : Fintype.card (ZMod 5)ˣ = 4 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime (by decide : Nat.Prime 5)]
  have hp : cyc 5 (lifted K' (τ ^ 4)) = 1 := by
    rw [map_pow, map_pow]
    simpa only [hc] using pow_card_eq_one (x := cyc 5 (lifted K' τ))
  have he : eps (lifted K' (τ ^ 4)) = 1 := by
    rw [← epsHom_apply, map_pow, map_pow, epsHom_apply, show 4 = 2 * 2 from rfl,
      pow_mul, eps_sq, one_pow]
  change lifted K' (τ ^ 4) (principal 5) = _ ∧ lifted K' (τ ^ 4) I = _
  rw [cyc_spec _ (principal_primitive 5).pow_eq_one, hp, map_I, he, one_mul]
  exact ⟨pow_one _, rfl⟩

variable {R : Type} [CommGroup R]

/-- A fourth-power invariant function has no nontrivial cubic Fourier modes. -/
private lemma coeff_lower_nonneg [Fintype R] (f : R → ℂ) (hf : ∀ g, 0 < l (f g))
    (hfix : ∀ g a, f (g * a ^ 4) = f g) (ψ : R →* ℂ) (hc : ∀ a, ψ (a ^ 4) = ψ a) :
    0 ≤ l (coeff f ψ) := by
  by_cases h : coeff f ψ = 0
  · simp [h, l]
  have hψ : ψ = 1 := by
    apply MonoidHom.ext
    intro a
    change ψ a = 1
    apply mul_right_cancel₀ h
    rw [one_mul, ← hc a, coeff, ← mul_div_assoc, mul_sum]
    symm
    refine congrArg (· / _) (Fintype.sum_equiv (Equiv.mulRight (a ^ 4)) _ _ fun g => ?_)
    change f g * ψ g⁻¹ = ψ (a ^ 4) * (f (g * a ^ 4) * ψ (g * a ^ 4)⁻¹)
    rw [hfix, mul_left_comm (ψ _), ← map_mul, mul_inv_rev, mul_inv_cancel_left]
  rw [hψ, coeff]
  simp only [MonoidHom.one_apply, mul_one]
  rw [← ofReal_natCast, l, div_ofReal_re, div_ofReal_im, ← add_div, re_sum, im_sum,
    ← sum_add_distrib]
  exact div_nonneg (sum_nonneg fun g _ => (hf g).le) (by positivity)

variable {x' : K'} {L' : IntermediateField K' ℂ} [IsAbelianGalois K' L']
  (M : Model x' L' 5 R)

private def topWeight (X : ℂ) (a : Word 5) : ℂ :=
  (↑(d 5 * 25) : ℂ) * weight X a

private def upper (g : R) : ℂ :=
  ∑ a : Word 5, topWeight (algebraMap K' ℂ x') a * M.modeAt lastLevel a g

private def remainder (g : R) : ℂ := M.eval 1 g - upper M g

private lemma map_principal (hx : ‖algebraMap K' ℂ x'‖ < 1) (σ : Gal(ℂ/K')) :
    σ (F (algebraMap K' ℂ x') (principal 5)) = M.eval 1 (M.read σ) := by
  simpa only [show (1 : (ZMod 5)ˣ).val.val = 1 from rfl, pow_one] using M.map_F hx σ 1

private lemma remainder_read (hx : ‖algebraMap K' ℂ x'‖ < 1) (σ : Gal(ℂ/K')) :
    remainder M (M.read σ) = lower (σ (principal 5)) (σ I) := by
  rw [remainder, ← map_principal M hx, sub_eq_iff_eq_add,
    F_orbit x' hx (by decide : 0 < 5) (principal_primitive 5).pow_eq_one,
    ← sum_erase_add _ _ (mem_univ lastLevel), ← add_assoc, lower]
  congr 1
  · refine congrArg (_ + ·) (sum_congr rfl fun k hk => ?_)
    have hk5 : k.val < 5 := lt_of_le_of_ne (mem_Icc.mp k.property).2
      (fun he => (mem_erase.mp hk).1 (Subtype.ext he))
    rw [← B_orbit x' hx, B_of_lt_five (mem_Icc.mp k.property).1 hk5, map_add, map_one]
  · have hw := W_of_primitive_five ((principal_primitive 5).map_of_injective σ.injective)
    simp only [upper, topWeight, M.mode_read, hw, ofReal_mul, ofReal_ofNat, mul_sum, mul_assoc]

private lemma upper_coeff_pos [Fintype R] (hx : ‖algebraMap K' ℂ x'‖ < 1)
    (hcov : Covered x' L' 5) (χ : Gal(L'/K') →* ℂ) :
    0 < l (coeff (upper M) (χ.comp M.res)) := by
  obtain ⟨a, ha⟩ := hcov χ
  have he : M.modeAt lastLevel a = χ.comp M.res := by
    apply MonoidHom.ext
    intro g
    obtain ⟨σ, rfl⟩ := M.onto g
    rw [M.mode_read, MonoidHom.comp_apply, M.res_read]
    exact (ha σ).symm
  change 0 < l (Hilbert12.resolvent (upper M) (χ.comp M.res) / (Fintype.card R : ℂ))
  rw [Hilbert12.resolvent_expansion (f := upper M) (ι := Word 5) (χ := M.modeAt lastLevel)
      (c := topWeight (algebraMap K' ℂ x')) (fun _ => rfl),
    mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),
    l, re_sum, im_sum, ← sum_add_distrib]
  refine sum_pos (fun b _ => ?_) ⟨a, by simp [he]⟩
  have hd : 0 < d 5 := Hilbert12.TorsionSeparation.factorialCoeff_decay.pos _ (by decide)
  rw [topWeight, re_ofReal_mul, im_ofReal_mul, ← mul_add]
  exact mul_pos (mul_pos hd (by norm_num)) (weight_pos (by decide) hx b)

private lemma remainder_coeff_nonneg [Fintype R] [FiniteDimensional K' L']
    (hx : ‖algebraMap K' ℂ x'‖ < 1) (hdeg : Module.finrank K' L' = 3)
    (χ : Gal(L'/K') →* ℂ) : 0 ≤ l (coeff (remainder M) (χ.comp M.res)) := by
  refine coeff_lower_nonneg _ ?_ ?_ _ ?_
  · intro g
    obtain ⟨σ, rfl⟩ := M.onto g
    rw [remainder_read M hx]
    refine lower_pos (((principal_primitive 5).map_of_injective σ.injective).norm'_eq_one
      (by decide)) ?_
    change 0 ≤ l (1 + σ.toRingEquiv I)
    rw [map_I]
    rcases sq_eq_one_iff.mp (eps_sq σ.toRingEquiv) with h | h <;> norm_num [h, l]
  · intro g a
    obtain ⟨σ, rfl⟩ := M.onto g
    obtain ⟨τ, rfl⟩ := M.onto a
    rw [← map_pow, ← map_mul, remainder_read M hx, remainder_read M hx,
      AlgEquiv.mul_apply, AlgEquiv.mul_apply, (fourth_fixes τ).1, (fourth_fixes τ).2]
  · intro a
    have hc : Nat.card Gal(L'/K') = 3 := by rw [IsGalois.card_aut_eq_finrank, hdeg]
    have hp (g : Gal(L'/K')) : g ^ 4 = g := by
      rw [pow_succ g 3, ← hc, pow_card_eq_one', one_mul]
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, map_pow, hp]

/-- A covered cyclic cubic is detected by the single order-five value. -/
theorem single_trace_five [FiniteDimensional K' L'] (hx : ‖algebraMap K' ℂ x'‖ < 1)
    (hdeg : Module.finrank K' L' = 3) (hcov : Covered x' L' 5) :
    TraceConclusion L' (F (algebraMap K' ℂ x') (principal 5)) := by
  obtain ⟨R, _, _, ⟨M⟩⟩ := exists_model x' hx L' 5
  have ht : principal 5 ∈ torsion := ⟨5, by decide, (principal_primitive 5).pow_eq_one⟩
  have ha := isAlgebraic_F x' hx ht
  refine traceConclusion_of_positive ha (commute_F x' hx ht) fun χ => ?_
  rw [M.coeff_projected ha (map_principal M hx)]
  have hsplit : M.eval 1 = fun g => remainder M g + upper M g := by
    funext g
    exact (sub_add_cancel _ _).symm
  rw [hsplit, coeff]
  simp only [add_mul, sum_add_distrib, add_div, l_add]
  exact add_pos_of_nonneg_of_pos (remainder_coeff_nonneg M hx hdeg χ)
    (upper_coeff_pos M hx hcov χ)

end TorsionFields.Five
