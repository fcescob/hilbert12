import Universal.FiveArithmetic
import Universal.FixedField

noncomputable section
namespace TorsionFields.Five
open IntermediateField Polynomial Finset
open scoped Classical IsMulCommutative

/-- The rational expression in the period from the cubic certificate. Expanding
`f(uY)` gives an equation linear in `s` after reduction by `s² = 3`. -/
theorem s_eq_period :
    let Y := 3 * A - 1
    s = -700002 * (p : ℂ) * (Y - 2) * (Y + 1) ^ 2 /
      (37 * ((700002 ^ 2 + 37 ^ 2 / 9) * Y ^ 3 - p * Y)) := by
  intro Y
  have hu : (u : ℂ) = 700002 + 37 * s / 3 := by
    change algebraMap K ℂ u = _
    simp only [u, map_add, map_div₀, map_mul, map_ofNat]
    rfl
  have h : 700002 * (p : ℂ) * (Y - 2) * (Y + 1) ^ 2 +
      s * (37 * ((700002 ^ 2 + 37 ^ 2 / 9) * Y ^ 3 - p * Y)) = 0 := by
    have he := aeval_w
    rw [cubic, show w = (u : ℂ) * Y from rfl, hu] at he
    simp only [map_sub, map_pow, aeval_X, map_mul, map_natCast, map_ofNat] at he
    norm_num [p] at he ⊢
    linear_combination he - (700002 * 37 ^ 2 / 3 + 37 ^ 3 * s / 27) * Y ^ 3 * s_sq
  have hd : 37 * ((700002 ^ 2 + 37 ^ 2 / 9) * Y ^ 3 - (p : ℂ) * Y) ≠ 0 := by
    intro hd
    rw [hd, mul_zero, add_zero] at h
    rcases mul_eq_zero.mp h with h₂ | h₁
    · have hY := sub_eq_zero.mp ((mul_eq_zero.mp h₂).resolve_left (by norm_num [p]))
      norm_num [hY, p] at hd
    · have hY := eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp h₁)
      norm_num [hY, p] at hd
  rw [eq_div_iff hd]
  linear_combination h

/-- The period itself, without adjoining the quadratic base, generates the
entire splitting field of the rational cubic. -/
theorem adjoin_A_rat : ℚ⟮A⟯ = L.restrictScalars ℚ := by
  have hA := mem_adjoin_simple_self ℚ A
  have hY : 3 * A - 1 ∈ ℚ⟮A⟯ := sub_mem (mul_mem (ofNat_mem _ _) hA) (one_mem _)
  have hp := ℚ⟮A⟯.natCast_mem p
  have hs : s ∈ ℚ⟮A⟯ := by
    rw [s_eq_period]
    exact div_mem (mul_mem (mul_mem (mul_mem (neg_mem (ofNat_mem _ _)) hp)
      (sub_mem hY (ofNat_mem _ _))) (pow_mem (add_mem hY (one_mem _)) _))
      (mul_mem (ofNat_mem _ _) (sub_mem (mul_mem (add_mem (pow_mem (ofNat_mem _ _) _)
        (div_mem (pow_mem (ofNat_mem _ _) _) (ofNat_mem _ _))) (pow_mem hY _)) (mul_mem hp hY)))
  refine le_antisymm (adjoin_simple_le_iff.mpr A_mem_L) ?_
  rw [← adjoin_A, K, adjoin_adjoin_left, adjoin_le_iff]
  exact Set.union_subset (Set.singleton_subset_iff.mpr hs) (Set.singleton_subset_iff.mpr hA)

theorem not_isAbelianGalois_L_rat : ¬ IsAbelianGalois ℚ L := by
  intro h
  obtain ⟨e⟩ := gal_L_rat
  have hc (g g' : Equiv.Perm (Fin 3)) : g * g' = g' * g := by
    apply e.symm.injective
    rw [map_mul, map_mul, mul_comm']
  have he := congrArg (fun f : Equiv.Perm (Fin 3) => f 0) (hc (Equiv.swap 0 1) (Equiv.swap 1 2))
  exact absurd he (by decide)

theorem L_not_le_KAb : ¬ L.restrictScalars ℚ ≤ KAb ℚ := by
  intro h
  have : Algebra.IsAlgebraic ℚ (L.restrictScalars ℚ) := inferInstanceAs (Algebra.IsAlgebraic ℚ L)
  exact not_isAbelianGalois_L_rat (isAbelianGalois_of_complex_commute (L.restrictScalars ℚ)
    fun _ hz => commute_of_mem_abelian (KAb ℚ) (h hz))

theorem A_not_mem_KAb : A ∉ KAb ℚ := by
  intro h
  exact L_not_le_KAb (adjoin_A_rat ▸ adjoin_simple_le_iff.mpr h)

/-- Although `w` generates only a cubic field over `ℚ`, its three conjugates
would all lie in the normal extension `ℚᵃᵇ`, forcing the same contradiction. -/
theorem w_not_mem_KAb : w ∉ KAb ℚ := by
  intro hw
  apply L_not_le_KAb
  rw [adjoin_cubic_roots, rootSet_cubic, adjoin_le_iff]
  rintro _ ⟨i, rfl⟩
  obtain ⟨σ, rfl⟩ := frobIndex_surjective finrank_L i
  rw [← map_w norm_X₀_lt_one]
  let τ := σ.restrictScalars ℚ
  let y : KAb ℚ := ⟨w, hw⟩
  exact (AlgEquiv.restrictNormal_apply (KAb ℚ) τ y) ▸ (τ.restrictNormal (KAb ℚ) y).property

private lemma l_div_nat_pos {z : ℂ} {n : ℕ} (hn : 0 < n) :
    0 < l (z / (n : ℂ)) ↔ 0 < l z := by
  rw [l, l, ← Complex.ofReal_natCast, Complex.div_ofReal_re, Complex.div_ofReal_im, ← add_div,
    div_pos_iff_of_pos_right (Nat.cast_pos.mpr hn)]

/-- Apply the cone estimate to the word with this one frequency and four
zero frequencies. The extra normalization factors are positive real numbers. -/
private lemma period_weight_pos (a : ZMod block.m) : 0 < l (block.R X₀ 1 a / (block.m : ℂ)) := by
  let v : Word 5 := (0, fun j => ⟨block, if j = 0 then a else 0⟩)
  have h := weight_pos (by decide) norm_X₀_lt_one v
  have h₀ : block.R X₀ 1 0 = 1 := by simp [Block.R, Hilbert12.Circular.R]
  simp only [weight, v, Fin.val_zero, pow_zero, one_mul, prod_div_distrib, prod_const,
    card_univ, Fintype.card_fin, ← Nat.cast_pow] at h
  have hm : 0 < block.m := NeZero.pos _
  rw [prod_eq_single_of_mem 0 (mem_univ _) (fun j _ hj => by simp [hj, h₀]), ite_eq_left rfl,
    l_div_nat_pos (pow_pos (card_pos (by decide : 2 ≤ 5)) 5), l_div_nat_pos (pow_pos hm 5)] at h
  exact (l_div_nat_pos hm).mpr h

private def periodChar (a : ZMod block.m) : Gal(L/K) →* ℂ :=
  ((AddChar.zmodChar 3 (principal_primitive 3).pow_eq_one).toMonoidHom.comp
    (label finrank_L).toMonoidHom) ^ a.val

private lemma periodChar_restrict (a : ZMod block.m) (σ : Gal(ℂ/K)) :
    periodChar a (σ.restrictNormal L) = block.phase X₀ σ.toRingEquiv ^ a.val := by
  change (principal 3 ^ (label finrank_L (σ.restrictNormal L)).toAdd.val) ^ a.val = _
  rw [label_restrict]
  exact congrArg (· ^ a.val) (block.phase_eq_frobIndex x norm_X₀_lt_one σ).symm

private lemma tracePoint_A : tracePoint L A = ⟨A, A_mem_L⟩ := by
  apply Subtype.ext
  obtain ⟨ι, _, _, τ, hfix, he⟩ := tracePoint_average L (z := A)
    (block.C_isIntegral x norm_X₀_lt_one).isAlgebraic
  simpa [fun i => hfix i A A_mem_L] using he

private lemma period_expansion (g : Gal(L/K)) : projected L A g =
    ∑ a : ZMod block.m, block.R X₀ 1 a / (block.m : ℂ) * periodChar a g := by
  obtain ⟨σ, rfl⟩ := complex_restrict_surjective L g
  rw [projected, tracePoint_A, AlgEquiv.restrictNormalHom_apply]
  change σ A = ∑ a : ZMod block.m, block.R X₀ 1 a / (block.m : ℂ) * periodChar a (σ.restrictNormal L)
  rw [A, X₀, block.map_C x norm_X₀_lt_one, sum_div]
  refine sum_congr rfl fun a _ => ?_
  rw [periodChar_restrict, X₀, div_mul_eq_mul_div, mul_comm]

theorem positive_A : Positive (projected L A) := by
  intro χ
  obtain ⟨i, ha⟩ := character_eq_phase_pow finrank_L χ
  let a : ZMod block.m := i
  have he : periodChar a = χ := by
    apply MonoidHom.ext
    intro g
    obtain ⟨σ, rfl⟩ := complex_restrict_surjective L g
    exact (periodChar_restrict a σ).trans (ha σ).symm
  change 0 < l (Hilbert12.resolvent (projected L A) χ / (Fintype.card Gal(L/K) : ℂ))
  rw [Hilbert12.resolvent_expansion (χ := periodChar) (c := fun a => block.R X₀ 1 a / (block.m : ℂ))
      period_expansion, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),
    l, Complex.re_sum, Complex.im_sum, ← sum_add_distrib]
  exact sum_pos (fun b _ => period_weight_pos b) ⟨a, by simp [he]⟩

theorem completelyNormal_A : CompletelyNormal L (⟨A, A_mem_L⟩ : L) := by
  rw [← tracePoint_A]
  exact positive_A.completelyNormal

end TorsionFields.Five
