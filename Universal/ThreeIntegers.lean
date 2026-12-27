import Universal.FiveArithmetic

noncomputable section
namespace TorsionFields.Five
open NumberField IntermediateField Polynomial

private lemma exists_coeffs (y : K) :
    ∃ a b : ℚ, y = algebraMap ℚ K a + algebraMap ℚ K b * sqrtThree := by
  have h : sqrtThree * sqrtThree = (3 : ℚ) • (1 : K) + (0 : ℚ) • sqrtThree := by
    rw [← sq, sqrtThree_sq, zero_smul, add_zero, ← Algebra.algebraMap_eq_smul_one, map_ofNat]
  obtain ⟨z, hz⟩ := (QuadraticAlgebra.lift_surjective_iff h).mpr
    (adjoin.powerBasis s_int).adjoin_gen_eq_top y
  refine ⟨z.re, z.im, ?_⟩
  rw [QuadraticAlgebra.lift_apply_apply, Algebra.smul_def, Algebra.smul_def, mul_one] at hz
  exact hz.symm

private lemma trace_sqrtThree : Algebra.trace ℚ K sqrtThree = 0 := by
  have hm : minpoly ℚ s = X ^ 2 - C 3 := by
    apply eq_of_dvd_of_natDegree_le_of_leadingCoeff
    · apply minpoly.dvd
      rw [map_sub, map_pow, aeval_X, aeval_C, map_ofNat, s_sq, sub_self]
    · rw [natDegree_X_pow_sub_C, ← adjoin.finrank s_int]
      exact finrank_K.ge
    · exact (minpoly.monic s_int).leadingCoeff.trans
        (monic_X_pow_sub_C _ (by decide : 2 ≠ 0)).leadingCoeff.symm
  change Algebra.trace ℚ ℚ⟮s⟯ (AdjoinSimple.gen ℚ s) = 0
  rw [trace_adjoinSimpleGen s_int, hm, nextCoeff_of_natDegree_pos] <;>
    norm_num [natDegree_X_pow_sub_C, coeff_X_pow, coeff_C]

private lemma trace_coeffs (a b : ℚ) :
    Algebra.trace ℚ K (algebraMap ℚ K a + algebraMap ℚ K b * sqrtThree) = 2 * a := by
  rw [← Algebra.smul_def, map_add, Algebra.trace_algebraMap, finrank_K, map_smul,
    trace_sqrtThree, smul_zero, add_zero, two_smul, two_mul]

private lemma norm_coeffs (a b : ℚ) :
    Algebra.norm ℚ (algebraMap ℚ K a + algebraMap ℚ K b * sqrtThree) = a ^ 2 - 3 * b ^ 2 := by
  let : Algebra.IsQuadraticExtension ℚ K := { finrank_eq_two' := finrank_K }
  have h := Algebra.IsQuadraticExtension.sq_sub_trace_smul_add_norm_eq_zero ℚ
    (algebraMap ℚ K a + algebraMap ℚ K b * sqrtThree)
  rw [trace_coeffs, Algebra.smul_def, map_mul, map_ofNat] at h
  apply (algebraMap ℚ K).injective
  rw [map_sub, map_mul, map_ofNat, map_pow, map_pow]
  linear_combination h - (algebraMap ℚ K b) ^ 2 * sqrtThree_sq

private lemma integral_of_three_mul_sq (y : ℚ) (m : ℤ) (h : 3 * y ^ 2 = m) :
    ∃ k : ℤ, y = k := by
  have he : Rat.divInt m 3 = y ^ 2 := by
    rw [Rat.divInt_eq_div, ← h]
    push_cast
    ring
  have hd := Rat.den_dvd m 3
  rw [he, Rat.den_pow] at hd
  have hle : y.den ^ 2 ≤ 3 := by exact_mod_cast Int.le_of_dvd (by decide : (0 : ℤ) < 3) hd
  have hden : y.den = 1 := by nlinarith [y.den_pos]
  exact ⟨_, (Rat.coe_int_num_of_den_eq_one hden).symm⟩

private lemma integral_coeffs (a b : ℚ) (t n : ℤ) (ht : 2 * a = t)
    (hn : a ^ 2 - 3 * b ^ 2 = n) : ∃ r i : ℤ, a = r ∧ b = i := by
  obtain ⟨k, hk⟩ := integral_of_three_mul_sq (2 * b) (t ^ 2 - 4 * n) (by
    push_cast
    rw [← ht, ← hn]
    ring)
  have h : t ^ 2 - 3 * k ^ 2 = 4 * n := by
    have he : (t : ℚ) ^ 2 - 3 * (k : ℚ) ^ 2 = 4 * (n : ℚ) := by
      rw [← ht, ← hk, ← hn]
      ring
    exact_mod_cast he
  have hd : 2 ∣ t ∧ 2 ∣ k := by
    have ht' := Int.sq_emod_four t
    have hk' := Int.sq_emod_four k
    omega
  obtain ⟨⟨r, rfl⟩, ⟨i, rfl⟩⟩ := hd
  push_cast at ht hk
  exact ⟨r, i, by linarith only [ht], by linarith only [hk]⟩

private lemma coe_realize (z : Zsqrtd 3) :
    (realize z : K) = algebraMap ℚ K (z.re : ℚ) + algebraMap ℚ K (z.im : ℚ) * sqrtThree := by
  change algebraMap (𝓞 K) K (realize z) = _
  rw [realize_val, map_add, map_mul, map_intCast, map_intCast, map_intCast, map_intCast]
  rfl

theorem realize_surjective : Function.Surjective realize := by
  intro y
  obtain ⟨a, b, hy⟩ := exists_coeffs (y : K)
  obtain ⟨r, i, hr, hi⟩ := integral_coeffs a b (Algebra.trace ℤ (𝓞 K) y) (Algebra.norm ℤ y)
    (by rw [Algebra.coe_trace_int, hy, trace_coeffs])
    (by rw [Algebra.coe_norm_int, hy, norm_coeffs])
  refine ⟨⟨r, i⟩, RingOfIntegers.ext ?_⟩
  rw [coe_realize, hy, hr, hi]

def integerEquiv : Zsqrtd 3 ≃+* 𝓞 K :=
  RingEquiv.ofBijective realize ⟨realize_injective, realize_surjective⟩

theorem norm_realize (z : Zsqrtd 3) : Algebra.norm ℤ (realize z) = z.norm := by
  apply Int.cast_injective (α := ℚ)
  rw [Algebra.coe_norm_int, coe_realize, norm_coeffs, Zsqrtd.norm_def]
  push_cast
  ring

end TorsionFields.Five
