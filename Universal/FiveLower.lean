import Universal.FiveArithmetic

noncomputable section
namespace TorsionFields.Five
open IntermediateField Finset Complex
open scoped Classical BigOperators

private theorem cyclo_data (n : ℕ) [NeZero n] :
    FiniteDimensional K K⟮principal n⟯ ∧ IsAbelianGalois K K⟮principal n⟯ ∧
      Module.finrank K K⟮principal n⟯ ∣ n.totient := by
  let E := K⟮principal n⟯
  have hz := principal_primitive n
  have hi : IsIntegral K (principal n) := (hz.isIntegral (NeZero.pos n)).tower_top
  let : IsCyclotomicExtension {n} K E := by
    change IsCyclotomicExtension {n} K E.toSubalgebra
    rw [show E = K⟮principal n⟯ from rfl, adjoin_simple_toSubalgebra_of_isAlgebraic hi.isAlgebraic]
    exact hz.adjoin_isCyclotomicExtension K
  let : FiniteDimensional K E := adjoin.finiteDimensional hi
  let : IsAbelianGalois K E := IsCyclotomicExtension.isAbelianGalois {n} K E
  have hd := Subgroup.card_dvd_of_injective _
    ((IsCyclotomicExtension.zeta_spec n K E).autToPow_injective K)
  rw [IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient] at hd
  exact ⟨inferInstanceAs (FiniteDimensional K E), inferInstanceAs (IsAbelianGalois K E), hd⟩

/-- The exponent 37 fixes the twelfth roots of unity and squares the fifth roots. -/
private theorem square_aut : ∃ σ : Gal(ℂ/K), σ (principal 5) = principal 5 ^ 2 := by
  obtain ⟨σ, hσ⟩ := cyc_surjective 60 (ZMod.unitOfCoprime 37 (by decide))
  have act {z : ℂ} (h : z ^ 60 = 1) : σ z = z ^ 37 := by
    rw [cyc_spec σ h, hσ]; rfl
  have hI : σ I = I := by
    rw [act (by rw [show 60 = 4 * 15 from rfl, pow_mul, I_pow_four, one_pow]),
      show 37 = 4 * 9 + 1 from rfl, pow_add, pow_mul, I_pow_four, one_pow, one_mul, pow_one]
  have h₃ : σ (principal 3) = principal 3 := by
    have h := (principal_primitive 3).pow_eq_one
    rw [act (by rw [show 60 = 3 * 20 from rfl, pow_mul, h, one_pow]),
      show 37 = 3 * 12 + 1 from rfl, pow_add, pow_mul, h, one_pow, one_mul, pow_one]
  have hs : σ s = s := by
    have hz := (principal_primitive 3).geom_sum_eq_zero (by decide)
    norm_num [sum_range_succ] at hz
    have hs' : s ^ 2 = (I * (1 + 2 * principal 3)) ^ 2 := by
      rw [s_sq, mul_pow, I_sq]
      linear_combination 4 * hz
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs' with h | h <;>
      rw [h] <;> simp only [map_neg, map_mul, map_add, map_one, map_ofNat, hI, h₃]
  have hfix : σ.toRingHom.toRatAlgHom.comp K.val = K.val :=
    (adjoin.powerBasis s_int).algHom_ext hs
  refine ⟨{ σ with commutes' := fun a => DFunLike.congr_fun hfix a }, ?_⟩
  change σ (principal 5) = _
  have h := (principal_primitive 5).pow_eq_one
  rw [act (by rw [show 60 = 5 * 12 from rfl, pow_mul, h, one_pow]),
    show 37 = 5 * 7 + 2 from rfl, pow_add, pow_mul, h, one_pow, one_mul]

theorem finrank_principal_twenty_dvd : Module.finrank K K⟮principal 20⟯ ∣ 8 := by
  simpa only [show Nat.totient 20 = 8 by decide] using (cyclo_data 20).2.2

theorem finrank_principal_five : Module.finrank K K⟮principal 5⟯ = 4 := by
  let E := K⟮principal 5⟯
  let : FiniteDimensional K E := (cyclo_data 5).1
  let : IsAbelianGalois K E := (cyclo_data 5).2.1
  have hd : Module.finrank K E ∣ 4 := by
    simpa only [show Nat.totient 5 = 4 by decide] using (cyclo_data 5).2.2
  have hd' : ¬Module.finrank K E ∣ 2 := by
    obtain ⟨σ, hσ⟩ := square_aut
    intro h
    rw [← IsGalois.card_aut_eq_finrank] at h
    obtain ⟨a, ha⟩ := h
    have he : (σ ^ 2).restrictNormal E = 1 := by
      change AlgEquiv.restrictNormalHom E (σ ^ 2) = 1
      rw [map_pow, ha, pow_mul, pow_card_eq_one', one_pow]
    have hp := (AlgEquiv.restrictNormal_eq_one_iff E (σ ^ 2)).mp he _
      (mem_adjoin_simple_self K (principal 5))
    rw [sq, AlgEquiv.mul_apply, hσ, map_pow, hσ, ← pow_mul] at hp
    exact absurd ((principal_primitive 5).pow_inj (show 2 * 2 < 5 by decide)
      (show 1 < 5 by decide) (hp.trans (pow_one _).symm)) (by decide)
  change Module.finrank K E = 4
  have hb := Nat.le_of_dvd (by decide : 0 < 4) hd
  generalize Module.finrank K E = n at *
  interval_cases n <;> first | rfl | exact absurd (by decide) hd' | exact absurd hd (by decide)

theorem inf_principal_five : ℚ⟮principal 5⟯ ⊓ K = ⊥ := by
  have hi : IsIntegral ℚ (principal 5) := ((principal_primitive 5).isIntegral (by decide)).tower_top
  let : FiniteDimensional ℚ ℚ⟮principal 5⟯ := adjoin.finiteDimensional hi
  have hr : Module.finrank ℚ ℚ⟮principal 5⟯ = 4 := by
    rw [adjoin.finrank hi, ← (principal_primitive 5).minpoly_eq_cyclotomic_of_irreducible
      (Polynomial.cyclotomic.irreducible_rat (by decide)), Polynomial.natDegree_cyclotomic]
    decide
  rw [inf_comm]
  apply IntermediateField.LinearDisjoint.inf_eq_bot
  apply IntermediateField.LinearDisjoint.of_finrank_sup
  rw [← restrictScalars_adjoin_eq_sup, hr]
  change Module.finrank ℚ K⟮principal 5⟯ = _
  rw [← Module.finrank_mul_finrank ℚ K K⟮principal 5⟯, finrank_principal_five]

/-- The terms after the affine part and strictly below level five. -/
def lowerRemainder : ℂ :=
  ∑ k ∈ Icc 2 4, (d k : ℂ) * W (principal 5) k * B k X₀ 1

def belowFive : ℂ := 2 + principal 5 + lowerRemainder

private abbrev E₂₀ := K⟮principal 20⟯
local instance : FiniteDimensional K E₂₀ := (cyclo_data 20).1
local instance : IsAbelianGalois K E₂₀ := (cyclo_data 20).2.1

private lemma mem_twenty {z : ℂ} (hz : z ^ 20 = 1) : z ∈ E₂₀ := by
  obtain ⟨j, _, hj⟩ := (principal_primitive 20).eq_pow_of_pow_eq_one hz
  rw [← hj]
  exact pow_mem (mem_adjoin_simple_self _ _) _

private lemma five_mem_twenty : principal 5 ∈ E₂₀ := by
  apply mem_twenty
  rw [show 20 = 5 * 4 from rfl, pow_mul, (principal_primitive 5).pow_eq_one, one_pow]

private lemma cast_d (k : ℕ) : (d k : ℂ) = 1 / ((2 * k ^ 2).factorial : ℂ) := by
  rw [d, Hilbert12.TorsionSeparation.factorialCoeff, ofReal_div, ofReal_one, ofReal_natCast]

theorem lowerRemainder_mem : lowerRemainder ∈ K⟮principal 20⟯ := by
  have hi : I ∈ E₂₀ := mem_twenty (by rw [show 20 = 4 * 5 from rfl, pow_mul, I_pow_four, one_pow])
  refine E₂₀.sum_mem fun k hk => ?_
  obtain ⟨hl, hu⟩ := mem_Icc.mp hk
  rw [B_of_lt_five hl (by omega), cast_d]
  refine mul_mem (mul_mem (div_mem (one_mem _) (E₂₀.natCast_mem _)) ?_)
    (add_mem (one_mem _) hi)
  exact E₂₀.prod_mem fun j _ => mul_mem (sub_mem (one_mem _) (pow_mem five_mem_twenty j))
    (sub_mem (one_mem _) (inv_mem (pow_mem five_mem_twenty j)))

theorem belowFive_mem : belowFive ∈ K⟮principal 20⟯ :=
  add_mem (add_mem (ofNat_mem _ _) five_mem_twenty) lowerRemainder_mem

/-- The trace lies in both the cyclotomic field and the cubic field. -/
private lemma trace_mem {z : ℂ} (hz : z ∈ E₂₀) : (tracePoint L z : ℂ) ∈ K := by
  have hc : (Module.finrank K E₂₀).Coprime (Module.finrank K L) := by
    rw [finrank_L]
    exact Nat.Coprime.of_dvd_left finrank_principal_twenty_dvd (by decide)
  have hi : E₂₀ ⊓ L = ⊥ := IntermediateField.LinearDisjoint.inf_eq_bot
    (IntermediateField.LinearDisjoint.of_finrank_coprime hc)
  have ha : IsAlgebraic K z := (Algebra.IsAlgebraic.isAlgebraic (⟨z, hz⟩ : E₂₀)).algHom E₂₀.val
  have hm : (tracePoint L z : ℂ) ∈ E₂₀ ⊓ L := ⟨adjoin_simple_le_iff.mpr hz
    (tracePoint_mem_adjoin L ha (commute_of_mem_abelian E₂₀ hz)), (tracePoint L z).property⟩
  rw [hi, mem_bot] at hm
  obtain ⟨a, ha⟩ := hm
  exact ha ▸ a.property

theorem tracePoint_belowFive_mem : (tracePoint L belowFive : ℂ) ∈ K := trace_mem belowFive_mem

theorem tracePoint_belowFive_mem_range : tracePoint L belowFive ∈ Set.range (algebraMap K L) :=
  ⟨⟨_, tracePoint_belowFive_mem⟩, rfl⟩

private def lift₂₀ (g : Gal(E₂₀/K)) : Gal(ℂ/K) := (complex_restrict_surjective E₂₀ g).choose

private def mean₂₀ (z : ℂ) : ℂ := 𝔼 g : Gal(E₂₀/K), lift₂₀ g z

private lemma mean_translate {z : ℂ} (hz : z ∈ E₂₀) (σ : Gal(ℂ/K)) :
    mean₂₀ (σ z) = mean₂₀ z := by
  let r : Gal(ℂ/K) →* Gal(E₂₀/K) := AlgEquiv.restrictNormalHom E₂₀
  have hr (g) : r (lift₂₀ g) = g := (complex_restrict_surjective E₂₀ g).choose_spec
  refine Fintype.expect_equiv (Equiv.mulRight (r σ)) _ _ fun g => ?_
  change (lift₂₀ g * σ) z = lift₂₀ (g * r σ) z
  have h : r (lift₂₀ g * σ) = r (lift₂₀ (g * r σ)) := by rw [map_mul, hr, hr]
  exact (AlgEquiv.restrictNormalHom_apply E₂₀ _ ⟨z, hz⟩).symm.trans
    ((congrArg (fun t : Gal(E₂₀/K) => (t ⟨z, hz⟩ : ℂ)) h).trans
      (AlgEquiv.restrictNormalHom_apply E₂₀ _ ⟨z, hz⟩))

/-- Averaging all translates of the normalized trace changes neither its value
(in the base field) nor the uniform mean of the input (by translation). -/
private theorem trace_eq_mean {z : ℂ} (hz : z ∈ E₂₀) : (tracePoint L z : ℂ) = mean₂₀ z := by
  have ha : IsAlgebraic K z := (Algebra.IsAlgebraic.isAlgebraic (⟨z, hz⟩ : E₂₀)).algHom E₂₀.val
  obtain ⟨ι, _, _, τ, _, hτ⟩ := tracePoint_average L ha
  calc
    _ = 𝔼 g : Gal(E₂₀/K), lift₂₀ g (tracePoint L z) := by
      refine (Fintype.expect_const _).symm.trans (expect_congr rfl fun g _ => ?_)
      exact ((lift₂₀ g).commutes (⟨_, trace_mem hz⟩ : K)).symm
    _ = 𝔼 g : Gal(E₂₀/K), 𝔼 i, lift₂₀ g (τ i z) := by
      rw [hτ]
      simp only [Fintype.expect_eq_sum_div_card, map_div₀, map_sum, map_natCast]
    _ = _ := by
      rw [expect_comm]
      exact (expect_congr rfl fun i _ => mean_translate hz (τ i)).trans (Fintype.expect_const _)

private lemma mean_add (z y : ℂ) : mean₂₀ (z + y) = mean₂₀ z + mean₂₀ y := by
  simp only [mean₂₀, map_add, expect_add_distrib]

theorem tracePoint_principal_five : (tracePoint L (principal 5) : ℂ) = -1 / 4 := by
  obtain ⟨σ, hσ⟩ := square_aut
  have h (k : ℕ) : mean₂₀ (principal 5 ^ (2 * k)) = mean₂₀ (principal 5 ^ k) := by
    rw [pow_mul, ← hσ, ← map_pow]
    exact mean_translate (pow_mem five_mem_twenty k) σ
  have h₂ : mean₂₀ (principal 5 ^ 2) = mean₂₀ (principal 5) := by simpa using h 1
  have h₄ : mean₂₀ (principal 5 ^ 4) = mean₂₀ (principal 5) := (h 2).trans h₂
  have h₃ := (h 4).trans h₄
  rw [show 2 * 4 = 5 + 3 from rfl, pow_add, (principal_primitive 5).pow_eq_one, one_mul] at h₃
  have hg := congrArg mean₂₀ ((principal_primitive 5).geom_sum_eq_zero (by decide))
  have h₀ : mean₂₀ 0 = 0 := by simp [mean₂₀]
  have h₁ : mean₂₀ 1 = 1 := by simp [mean₂₀]
  norm_num [sum_range_succ, mean_add, h₀, h₁, h₂, h₃, h₄] at hg
  rw [trace_eq_mean five_mem_twenty]
  linear_combination hg / 4

theorem tracePoint_belowFive : (tracePoint L belowFive : ℂ) =
    2 - 1 / 4 + (tracePoint L lowerRemainder : ℂ) := by
  have h₂ : mean₂₀ 2 = 2 := by simp [mean₂₀, map_ofNat]
  rw [trace_eq_mean belowFive_mem, trace_eq_mean lowerRemainder_mem, belowFive, mean_add,
    mean_add, h₂, ← trace_eq_mean five_mem_twenty, tracePoint_principal_five]
  ring

private lemma norm_W_le {q : ℂ} (hq : ‖q‖ = 1) (k : ℕ) : ‖W q k‖ ≤ 4 ^ (k - 1) := by
  rw [W_unit hq, norm_real, Real.norm_of_nonneg (Hilbert12.TorsionSeparation.W_nonneg _ _),
    Hilbert12.TorsionSeparation.W]
  calc
    _ ≤ ∏ _j ∈ Ico 1 k, (4 : ℝ) := by
      refine prod_le_prod₀ (fun _ _ => sq_nonneg _) fun j _ => ?_
      have h := norm_sub_le (1 : ℂ) (q ^ j)
      rw [norm_one, norm_pow, hq, one_pow] at h
      nlinarith [norm_nonneg (1 - q ^ j)]
    _ = _ := by simp

theorem lowerMajorant_lt :
    3 * ∑ k ∈ Icc 2 4, 4 ^ (k - 1) * d k < 1 / 10 := by
  norm_num [show Icc 2 4 = ({2, 3, 4} : Finset ℕ) by decide, d,
    Hilbert12.TorsionSeparation.factorialCoeff, Nat.factorial]

/-- This bound applies before averaging, uniformly over all conjugates. -/
theorem norm_map_lowerRemainder_le (σ : Gal(ℂ/K)) :
    ‖σ lowerRemainder‖ ≤ 3 * ∑ k ∈ Icc 2 4, 4 ^ (k - 1) * d k := by
  have hq := ((principal_primitive 5).map_of_injective σ.injective).norm'_eq_one (by decide)
  have hI : ‖σ I‖ = 1 :=
    norm_eq_one_of_pow_eq_one (show σ I ^ 4 = 1 by rw [← map_pow, I_pow_four, map_one]) (by decide)
  have hi : ‖1 + σ I‖ ≤ 3 := by
    have h := norm_add_le (1 : ℂ) (σ I)
    rw [norm_one, hI] at h
    linarith
  rw [lowerRemainder, map_sum, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun k hk => ?_)
  obtain ⟨hl, hu⟩ := mem_Icc.mp hk
  have hd : 0 < d k := Hilbert12.TorsionSeparation.factorialCoeff_decay.pos _ hl
  rw [B_of_lt_five hl (by omega), cast_d, map_mul, map_mul, map_add, map_one, map_W,
    map_div₀, map_one, map_natCast, ← cast_d, norm_mul, norm_mul, norm_real,
    Real.norm_of_nonneg hd.le]
  calc
    _ ≤ d k * 4 ^ (k - 1) * 3 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (norm_W_le hq k) hd.le) hi (norm_nonneg _)
        (by positivity)
    _ = _ := by ring

theorem norm_lowerRemainder_lt : ‖lowerRemainder‖ < 1 / 10 :=
  (norm_map_lowerRemainder_le 1).trans_lt lowerMajorant_lt

theorem norm_tracePoint_lowerRemainder_lt :
    ‖(tracePoint L lowerRemainder : ℂ)‖ < 1 / 10 := by
  rw [trace_eq_mean lowerRemainder_mem, mean₂₀]
  refine lt_of_le_of_lt ?_ lowerMajorant_lt
  exact (RCLike.norm_expect_le (K := ℝ)).trans
    (expect_le univ_nonempty fun g _ => norm_map_lowerRemainder_le (lift₂₀ g))

theorem l_tracePoint_belowFive_pos : 0 < l (tracePoint L belowFive : ℂ) := by
  rw [tracePoint_belowFive]
  let z : ℂ := tracePoint L lowerRemainder
  have hr := (abs_le.mp (abs_re_le_norm z)).1
  have hi := (abs_le.mp (abs_im_le_norm z)).1
  have hb : ‖z‖ < 1 / 10 := norm_tracePoint_lowerRemainder_lt
  change 0 < l (2 - 1 / 4 + z)
  norm_num [l, div_re, div_im, normSq_apply]
  linarith

end TorsionFields.Five
