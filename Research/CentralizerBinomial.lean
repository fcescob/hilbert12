import Research.CentralizerTorsion
import Mathlib.RingTheory.MvPowerSeries.Derivative

/-! The binomial formula in the original coefficient ring, with denominators cleared. -/
namespace TorsionFields.Rigidity.Centralizer

open MvPowerSeries IsLocalRing

noncomputable section

variable {ι R : Type*} [CommRing R] {p : ℕ} {f : MvPowerSeries ι R}

private lemma pderiv_character [Fintype ι] (m : ι → ℕ) (i : ι) :
    pderiv i (∏ j, (1 + X j) ^ m j : MvPowerSeries ι R) * (1 + X i) =
      C (m i : R) * ∏ j, (1 + X j) ^ m j := by
  classical
  let u (j : ι) : MvPowerSeries ι R := (1 + X j) ^ m j
  have hz (s : Finset ι) (hi : i ∉ s) : pderiv i (∏ j ∈ s, u j) = 0 := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.prod_empty, pderiv_one]
    | @insert j s hj ih =>
      rw [Finset.mem_insert, not_or] at hi
      rw [Finset.prod_insert hj, Derivation.leibniz, ih hi.2, smul_zero, zero_add]
      simp [u, pderiv_X_of_ne (Ne.symm hi.1)]
  have he : pderiv i (u i) * (1 + X i) = C (m i : R) * u i := by
    unfold u
    cases m i with
    | zero => simp
    | succ k =>
      rw [pderiv_pow, map_add, pderiv_one, pderiv_X_self, zero_add, mul_one,
        Nat.succ_sub_one, mul_assoc, ← pow_succ, map_natCast]
  change pderiv i (∏ j, u j) * (1 + X i) = C (m i : R) * ∏ j, u j
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Derivation.leibniz,
    hz _ (Finset.notMem_erase i _), smul_zero, zero_add, smul_eq_mul, mul_assoc, he]
  ring

private lemma coeff_pderiv_mul_X (i : ι) (d : ι →₀ ℕ) (g : MvPowerSeries ι R) :
    coeff d (pderiv i g * X i) = coeff d g * d i := by
  by_cases h : d i = 0
  · rw [h, Nat.cast_zero, mul_zero]
    exact X_dvd_iff.mp (dvd_mul_left _ _) d h
  obtain ⟨e, rfl⟩ := le_iff_exists_add'.mp
    (show Finsupp.single i 1 ≤ d by simpa [Nat.one_le_iff_ne_zero] using h)
  rw [X_def, coeff_add_mul_monomial, mul_one, coeff_pderiv, Finsupp.add_apply,
    Finsupp.single_eq_same, Nat.cast_add, Nat.cast_one]

private lemma prod_step [Fintype ι] (w : ι → ℕ → R) (u : R) (d : ι →₀ ℕ) (i : ι)
    (h : w i (d i + 1) = w i (d i) * u) :
    (∏ j, w j ((d + Finsupp.single i 1 : ι →₀ ℕ) j)) = (∏ j, w j (d j)) * u := by
  classical
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
    ← Finset.prod_erase_mul _ (fun j => w j (d j)) (Finset.mem_univ i),
    Finsupp.add_apply, Finsupp.single_eq_same, h, mul_assoc]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Finset.mem_erase.mp hj).1, add_zero]

variable [Fintype ι] [hprime : Fact p.Prime] [IsLocalRing R] [IsDomain R] [CharZero R]
  [IsAdicComplete (maximalIdeal R) R]

/-- The pullback of the invariant differential is the fixed tangent row.
The proof differentiates the exact factorization at every finite level. -/
theorem Commutes.invariant_differential (hp : maximalIdeal R = Ideal.span {(p : R)})
    (τ : R ≃+* R) (hτ : ∀ a, residue R (τ a) = residue R a ^ p)
    (hf : Commutes p τ.toRingHom f) (i : ι) :
    pderiv i (1 + f) * (1 + X i) = C (linear f i) * (1 + f) := by
  have : IsAdicComplete (Ideal.span {(p : R)}) R := hp ▸ inferInstanceAs
    (IsAdicComplete (maximalIdeal R) R)
  have reg : IsLeftRegular (p : R) := fun _ _ h =>
    mul_left_cancel₀ (Nat.cast_ne_zero.mpr hprime.out.ne_zero) h
  have hs (a : R) : (p : R) ∣ τ.toRingHom a - a ^ p := by
    rw [← Ideal.mem_span_singleton, ← hp, ← residue_eq_zero_iff, map_sub, map_pow]
    exact sub_eq_zero.mpr (hτ a)
  ext d
  rw [IsHausdorff.eq_iff_smodEq (I := Ideal.span {(p : R)})]
  intro n
  simp only [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, SModEq.sub_mem,
    Ideal.mem_span_singleton]
  choose m _ hd using fun j => exists_nat_approx_of_fixed hp τ hτ (hf.fixed reg j) n
  obtain ⟨g, _, he⟩ := hf.factor reg hs n m hd
  obtain ⟨b, hb⟩ := hd i
  let F : MvPowerSeries ι R := ∏ j, (1 + X j) ^ m j
  let G := 1 + g
  let D := F * G ^ (p ^ n - 1) * pderiv i G * (1 + X i) - C b * F * G ^ (p ^ n)
  have hdif : pderiv i (1 + f) * (1 + X i) - C (linear f i) * (1 + f) =
      C ((p : R) ^ n) * D := by
    have hm : pderiv i F * (1 + X i) = C (m i : R) * F := pderiv_character m i
    change 1 + f = F * G ^ (p ^ n) at he
    rw [he, Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_mul, mul_assoc _ (pderiv i F),
      hm, pderiv_pow, sub_eq_iff_eq_add.mp hb, map_add C, map_mul C, map_pow C,
      map_natCast C p, Nat.cast_pow]
    unfold D
    ring
  rw [← map_sub, hdif, coeff_C_mul]
  exact dvd_mul_right _ _

/-- Coefficient recursion for the integral multivariate binomial character. -/
theorem Commutes.coeff_succ (hp : maximalIdeal R = Ideal.span {(p : R)})
    (τ : R ≃+* R) (hτ : ∀ a, residue R (τ a) = residue R a ^ p)
    (hf : Commutes p τ.toRingHom f) (d : ι →₀ ℕ) (i : ι) :
    coeff (d + Finsupp.single i 1) (1 + f) * ((d i : R) + 1) =
      coeff d (1 + f) * (linear f i - d i) := by
  have h := congrArg (coeff d) (hf.invariant_differential hp τ hτ i)
  rw [mul_add, mul_one, map_add, coeff_pderiv_mul_X, coeff_pderiv, coeff_C_mul] at h
  rw [mul_sub, mul_comm _ (linear f i), ← h, add_sub_cancel_right]

/-- Exact formal binomial formula: the coefficient of `X^d` in `1+f` is the
product of the generalized binomial coefficients of the tangent entries. We
multiply through by the nonzero multi-factorial, which need not be a unit. -/
theorem Commutes.binomial (hp : maximalIdeal R = Ideal.span {(p : R)})
    (τ : R ≃+* R) (hτ : ∀ a, residue R (τ a) = residue R a ^ p)
    (hf : Commutes p τ.toRingHom f) (d : ι →₀ ℕ) :
    coeff d (1 + f) * (∏ i, ((d i).factorial : R)) =
      ∏ i, ∏ k ∈ Finset.range (d i), (linear f i - k) := by
  apply (measure (fun e : ι →₀ ℕ => e.degree)).wf.induction d
  intro e ih
  by_cases hz : e = 0
  · simp [hz, hf.constant]
  obtain ⟨i, hi⟩ := e.support_nonempty_iff.mpr hz
  obtain ⟨d, rfl⟩ := le_iff_exists_add'.mp
    (show Finsupp.single i 1 ≤ e by simpa [Nat.one_le_iff_ne_zero] using hi)
  have hd := ih d (show d.degree < (d + Finsupp.single i 1).degree by simp)
  rw [prod_step (fun _ n => (n.factorial : R)) (d i + 1 : R) d i (by
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_comm]),
      prod_step (fun j n => ∏ k ∈ Finset.range n, (linear f j - k)) (linear f i - d i) d i
        (Finset.prod_range_succ _ _), ← hd, mul_comm (∏ j, ((d j).factorial : R)),
      ← mul_assoc, hf.coeff_succ hp τ hτ]
  ring

end
end TorsionFields.Rigidity.Centralizer
