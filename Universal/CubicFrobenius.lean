import Universal.FiveArithmetic

noncomputable section
namespace TorsionFields.Five
open NumberField Polynomial

private lemma root_cubic (j : ZMod 3) :
    rootAt j ^ 3 - 3 * (p : ℂ) * rootAt j - 2 * 700002 * (p : ℂ) = 0 := by
  simpa only [cubic, map_sub, map_pow, aeval_X, aeval_C, map_mul, map_natCast, map_ofNat]
    using aeval_rootAt norm_X₀_lt_one block_eval scaled_one scaled_two j

private def integralRoot (j : ZMod 3) : 𝓞 L :=
  ⟨⟨rootAt j, rootAt_mem_L j⟩, by
    refine ⟨(X : ℤ[X]) ^ 3 - C (3 * (p : ℤ)) * X - C (2 * 700002 * (p : ℤ)),
      by monicity!, ?_⟩
    rw [← aeval_def]
    apply L.val.injective
    simp only [map_sub, map_pow, aeval_X, map_mul, map_natCast, map_ofNat, map_zero]
    exact root_cubic j⟩

private def incl : 𝓞 L →+* ℂ := (algebraMap L ℂ).comp (algebraMap (𝓞 L) L)

private lemma incl_injective : Function.Injective incl :=
  fun _ _ h => RingOfIntegers.ext (Subtype.ext h)

private lemma incl_root (j : ZMod 3) : incl (integralRoot j) = rootAt j := rfl

private lemma integralRoot_map (g : Gal(L/K)) :
    RingOfIntegers.mapRingHom g.toRingHom (integralRoot 0) =
      integralRoot (label finrank_L g).toAdd := by
  obtain ⟨σ, rfl⟩ := complex_restrict_surjective L g
  apply incl_injective
  change (σ.restrictNormal L ⟨rootAt 0, rootAt_mem_L 0⟩ : ℂ) =
    rootAt (label finrank_L (σ.restrictNormal L)).toAdd
  rw [AlgEquiv.restrictNormal_apply, label_restrict]
  change σ (rootAt 0) = _
  rw [rootAt_zero]
  exact map_w norm_X₀_lt_one σ

private lemma roots_sum : rootAt 0 + rootAt 1 + rootAt 2 = 0 := by
  have hz : principal 3 ^ 2 + principal 3 + 1 = 0 := by
    apply (mul_eq_zero.mp (show (principal 3 - 1) * (principal 3 ^ 2 + principal 3 + 1) = 0 by
      linear_combination (principal_primitive 3).pow_eq_one)).resolve_left
    exact sub_ne_zero.mpr ((principal_primitive 3).ne_one (by decide))
  have h4 : principal 3 ^ 4 = principal 3 := by
    rw [pow_succ, (principal_primitive 3).pow_eq_one, one_mul]
  simp only [rootAt, shifted, ZMod.val_zero, show (1 : ZMod 3).val = 1 by rfl,
    show (2 : ZMod 3).val = 2 by rfl, mul_zero, mul_one, show 2 * 2 = 4 by rfl,
    pow_zero, pow_one, h4]
  linear_combination (u : ℂ) * (block.R X₀ 1 1 + block.R X₀ 1 2) * hz

-- The denominator-cleared shift formula simultaneously distinguishes the three
-- roots in every residue ring where its right hand side is nonzero.
private lemma roots_diff (j : ZMod 3) :
    (rootAt (j + 1) - rootAt (j + 2)) * (rootAt j ^ 2 - p) = 2 * 37 * (p : ℂ) * s := by
  have h : (rootAt 1 - rootAt 2) * (rootAt 0 ^ 2 - p) = 2 * 37 * (p : ℂ) * s := by
    have he := (eq_div_iff (by norm_num [p] : (2 * 37 * (p : ℂ)) ≠ 0)).mp s_eq_roots
    rw [← rootAt_zero] at he
    linear_combination -he - (rootAt 0 ^ 2 - p) * roots_sum
  obtain ⟨σ, rfl⟩ := frobIndex_surjective finrank_L j
  have hm (i : ZMod 3) : σ (rootAt i) = rootAt (shiftIndex σ + i) := by
    rw [rootAt, map_mul, show σ (u : ℂ) = (u : ℂ) from σ.commutes u, map_sub,
      map_mul, map_ofNat, map_one, map_shifted finrank_L, add_comm, rootAt]
  simpa only [map_mul, map_pow, map_sub, map_natCast, map_ofNat, hm, add_zero,
    show σ s = s from σ.commutes sqrtThree] using congrArg σ h

section Residue
variable (Q : Ideal (𝓞 L))

private def W (j : ZMod 3) := Ideal.Quotient.mk Q (integralRoot j)
private def S := Ideal.Quotient.mk Q (algebraMap (𝓞 K) (𝓞 L) sO)
private def orient := 2 * 37 * (p : 𝓞 L ⧸ Q) * S Q

private lemma S_sq : S Q ^ 2 = 3 := by
  rw [S, ← map_pow, ← map_pow, sO_sq, map_ofNat, map_ofNat]

private lemma S_relation {t : Zsqrtd 3}
    (hQ : Q.comap (algebraMap (𝓞 K) (𝓞 L)) = above11 t) :
    (t.re : 𝓞 L ⧸ Q) + t.im * S Q = 0 := by
  have h : realize t ∈ Q.comap (algebraMap (𝓞 K) (𝓞 L)) := by
    rw [hQ, above11]
    exact Ideal.subset_span (Set.mem_singleton _)
  have he := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_comap.mp h)
  simpa only [realize_val, map_add, map_mul, map_intCast, S] using he

private lemma W_cubic : W Q 0 ^ 3 - 3 * (p : 𝓞 L ⧸ Q) * W Q 0 - 2 * 700002 * p = 0 := by
  have h : integralRoot 0 ^ 3 - 3 * (p : 𝓞 L) * integralRoot 0 - 2 * 700002 * p = 0 := by
    apply incl_injective
    simpa only [map_sub, map_pow, map_mul, map_natCast, map_ofNat, map_zero, incl_root]
      using root_cubic 0
  simpa only [map_sub, map_pow, map_mul, map_natCast, map_ofNat, map_zero, W]
    using congrArg (Ideal.Quotient.mk Q) h

private lemma W_sum : W Q 0 + W Q 1 + W Q 2 = 0 := by
  have h : integralRoot 0 + integralRoot 1 + integralRoot 2 = 0 := by
    apply incl_injective
    simpa only [map_add, map_zero, incl_root] using roots_sum
  simpa only [map_add, map_zero, W] using congrArg (Ideal.Quotient.mk Q) h

private lemma W_diff (j : ZMod 3) :
    (W Q (j + 1) - W Q (j + 2)) * (W Q j ^ 2 - p) = orient Q := by
  have h : (integralRoot (j + 1) - integralRoot (j + 2)) * (integralRoot j ^ 2 - p) =
      2 * 37 * (p : 𝓞 L) * algebraMap (𝓞 K) (𝓞 L) sO := by
    apply incl_injective
    simp only [map_sub, map_pow, map_mul, map_natCast, map_ofNat, incl_root]
    exact roots_diff j
  simpa only [map_sub, map_pow, map_mul, map_natCast, map_ofNat, W, S, orient]
    using congrArg (Ideal.Quotient.mk Q) h

private lemma W_injective (hc : orient Q ≠ 0) : Function.Injective (W Q) := by
  intro i j hij
  by_contra hne
  obtain ⟨k, hk⟩ := (show ∀ i j : ZMod 3, i ≠ j → ∃ k,
    (k + 1 = i ∧ k + 2 = j) ∨ (k + 1 = j ∧ k + 2 = i) by decide) i j hne
  have he : W Q (k + 1) = W Q (k + 2) := by
    rcases hk with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h']
    · exact hij
    · exact hij.symm
  apply hc
  rw [← W_diff Q k, he, sub_self, zero_mul]

variable {Q} {g : Gal(L/K)} {n : ℕ}

private lemma label_of_power
    (hg : ∀ a : 𝓞 L, RingOfIntegers.mapRingHom g.toRingHom a - a ^ n ∈ Q)
    (hc : orient Q ≠ 0) {j : ZMod 3} (he : W Q 0 ^ n = W Q j) :
    (label finrank_L g).toAdd = j := by
  apply W_injective Q hc
  rw [← he, W, W, ← map_pow, ← integralRoot_map, Ideal.Quotient.eq]
  exact hg _

private lemma label_of_orientation [Q.IsPrime]
    (hg : ∀ a : 𝓞 L, RingOfIntegers.mapRingHom g.toRingHom a - a ^ n ∈ Q)
    (hc : orient Q ≠ 0) {j : ZMod 3} (hj : j = 1 ∨ j = 2)
    (he : (2 * W Q 0 ^ n + W Q 0) * (W Q 0 ^ 2 - p) =
      if j = 1 then orient Q else -orient Q) :
    (label finrank_L g).toAdd = j := by
  have h := W_diff Q 0
  rw [zero_add, zero_add] at h
  have hd : W Q 0 ^ 2 - p ≠ 0 := fun hd => hc (by rw [← h, hd, mul_zero])
  have ht : (2 : 𝓞 L ⧸ Q) ≠ 0 := fun ht => hc (by rw [orient, ht, zero_mul, zero_mul, zero_mul])
  apply label_of_power hg hc
  apply mul_left_cancel₀ ht
  apply add_right_cancel (b := W Q 0)
  apply mul_right_cancel₀ hd
  rw [he]
  rcases hj with rfl | rfl
  · rw [ite_eq_left rfl, ← h]
    linear_combination -(W Q 0 ^ 2 - p) * W_sum Q
  · rw [ite_eq_right (by decide), ← h]
    linear_combination -(W Q 0 ^ 2 - p) * W_sum Q

end Residue

-- Exact polynomial division certificates in the three characteristics.
section Arithmetic
variable {R : Type*} [CommRing R] (y : R)

private lemma power11 [CharP R 11]
    (h : y ^ 3 - 3 * (p : R) * y - 2 * 700002 * p = 0) :
    (2 * y ^ 11 + y) * (y ^ 2 - p) = -1 := by
  unfold p at *
  linear_combination (norm := (ring_nf; reduce_mod_char!))
    (2*y^10 - y^8 + 5*y^7 - 2*y^6 + 2*y^5 + 3*y^4 - y^3 + 4) * h

private lemma power13 [CharP R 13]
    (h : y ^ 3 - 3 * (p : R) * y - 2 * 700002 * p = 0) :
    (2 * y ^ 13 + y) * (y ^ 2 - p) = 8 := by
  unfold p at *
  linear_combination (norm := (ring_nf; reduce_mod_char!))
    (2*y^12 + 2*y^10 - 5*y^9 + 3*y^8 - 6*y^7 + 4*y^6 + 3*y^5 - 5*y^4 +
      y^3 - 2*y^2 + y + 2) * h

private lemma power107 [IsDomain R] [CharP R 107]
    (h : y ^ 3 - 3 * (p : R) * y - 2 * 700002 * p = 0) : y ^ 107 = y := by
  unfold p at h
  have he : (y - 5) * (y - 104) * (y - 105) = 0 := by
    linear_combination (norm := (ring_nf; reduce_mod_char!)) h
  simp only [mul_eq_zero, sub_eq_zero] at he
  rcases he with (rfl | rfl) | rfl <;> reduce_mod_char!

end Arithmetic

variable (Q : Ideal (𝓞 L)) [Q.IsPrime]

theorem frobenius_plus11 (hQ : Q.comap (algebraMap (𝓞 K) (𝓞 L)) = above11 plus11)
    (g : Gal(L/K)) (hg : ∀ a : 𝓞 L, RingOfIntegers.mapRingHom g.toRingHom a - a ^ 11 ∈ Q) :
    (label finrank_L g).toAdd = 2 := by
  have hs := S_relation Q hQ
  norm_num [plus11] at hs
  have : CharP (𝓞 L ⧸ Q) 11 := (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 11)).mpr (by
    norm_num
    linear_combination (2 * S Q - 1) * hs - 4 * S_sq Q)
  have hc : orient Q = 1 := by
    unfold orient p
    linear_combination (norm := (ring_nf; reduce_mod_char!)) -hs
  apply label_of_orientation hg (hc ▸ one_ne_zero) (Or.inr rfl)
  rw [ite_eq_right (by decide), hc]
  exact power11 _ (W_cubic Q)

theorem frobenius_minus11 (hQ : Q.comap (algebraMap (𝓞 K) (𝓞 L)) = above11 minus11)
    (g : Gal(L/K)) (hg : ∀ a : 𝓞 L, RingOfIntegers.mapRingHom g.toRingHom a - a ^ 11 ∈ Q) :
    (label finrank_L g).toAdd = 1 := by
  have hs := S_relation Q hQ
  norm_num [minus11] at hs
  have : CharP (𝓞 L ⧸ Q) 11 := (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 11)).mpr (by
    norm_num
    linear_combination (-2 * S Q - 1) * hs - 4 * S_sq Q)
  have hc : orient Q = -1 := by
    unfold orient p
    linear_combination (norm := (ring_nf; reduce_mod_char!)) hs
  apply label_of_orientation hg (hc ▸ neg_ne_zero.mpr one_ne_zero) (Or.inl rfl)
  rw [ite_eq_left rfl, hc]
  exact power11 _ (W_cubic Q)

theorem frobenius_13 (hQ : Q.comap (algebraMap (𝓞 K) (𝓞 L)) = above11 ⟨4, 1⟩)
    (g : Gal(L/K)) (hg : ∀ a : 𝓞 L, RingOfIntegers.mapRingHom g.toRingHom a - a ^ 13 ∈ Q) :
    (label finrank_L g).toAdd = 1 := by
  have hs := S_relation Q hQ
  norm_num at hs
  have : CharP (𝓞 L ⧸ Q) 13 := (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 13)).mpr (by
    norm_num
    linear_combination (4 - S Q) * hs + S_sq Q)
  have hc : orient Q = 8 := by
    unfold orient p
    linear_combination (norm := (ring_nf; reduce_mod_char!)) 11 * hs
  have hn : orient Q ≠ 0 := by
    rw [hc, ← Nat.cast_ofNat (R := 𝓞 L ⧸ Q), Ne, CharP.cast_eq_zero_iff _ 13]
    decide
  apply label_of_orientation hg hn (Or.inl rfl)
  rw [ite_eq_left rfl, hc]
  exact power13 _ (W_cubic Q)

theorem frobenius_107 (hQ : Q.comap (algebraMap (𝓞 K) (𝓞 L)) = above11 ⟨1, -6⟩)
    (g : Gal(L/K)) (hg : ∀ a : 𝓞 L, RingOfIntegers.mapRingHom g.toRingHom a - a ^ 107 ∈ Q) :
    (label finrank_L g).toAdd = 0 := by
  have hs := S_relation Q hQ
  norm_num at hs
  have : CharP (𝓞 L ⧸ Q) 107 := (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 107)).mpr (by
    norm_num
    linear_combination (-6 * S Q - 1) * hs - 36 * S_sq Q)
  have hc : orient Q = 90 := by
    unfold orient p
    linear_combination (norm := (ring_nf; reduce_mod_char!)) 17 * hs
  have hn : orient Q ≠ 0 := by
    rw [hc, ← Nat.cast_ofNat (R := 𝓞 L ⧸ Q), Ne, CharP.cast_eq_zero_iff _ 107]
    decide
  exact label_of_power hg hn (power107 _ (W_cubic Q))

end TorsionFields.Five
