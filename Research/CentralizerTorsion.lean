import Research.CentralizerCore
import Research.Lang

/-! Torsion action of a twisted centralizer. Instead of evaluating logarithms,
we integrate the quotient of its tangent row by `p^n` after subtracting digits. -/
namespace TorsionFields.Rigidity.Centralizer

open MvPowerSeries IsLocalRing

noncomputable section

variable {ι R : Type*} [CommRing R] {p : ℕ} {σ : R →+* R} {f : MvPowerSeries ι R}

lemma Commutes.map_power_torsion [Finite ι] [IsHausdorff (Ideal.span {(p : R)}) R]
    (hf : Commutes p σ f) (reg : IsLeftRegular (p : R)) {S : Type*} [CommRing S]
    (φ : MvPowerSeries ι R →+* S) {m : ℕ} (ht : ∀ i, (1 + φ (X i)) ^ m = 1) :
    (1 + φ f) ^ m = 1 := by
  have ha := hasSubst_of_constantCoeff_zero (power_tangent (ι := ι) (R := R) m).constant
  have he := map_eq_zero_of_variables (φ.comp (substAlgHom (R := R) ha).toRingHom) (by
    intro i
    change φ (substAlgHom ha (X i)) = 0
    rw [substAlgHom_X, power, map_sub, map_pow, map_add, map_one, ht, sub_self]) hf.constant
  change φ (substAlgHom ha f) = 0 at he
  rwa [substAlgHom_apply, hf.subst_power reg, map_sub, map_pow, map_add, map_one, sub_eq_zero] at he

variable [Fintype ι]

private theorem natural_row (p : ℕ) (σ : R →+* R) (m : ι → ℕ) :
    Commutes p σ ((∏ i, (1 + X i) ^ m i) - 1) ∧
      ∀ j, linear ((∏ i, (1 + X i) ^ m i : MvPowerSeries ι R) - 1) j = (m j : R) := by
  classical
  let F (s : Finset ι) : MvPowerSeries ι R := (∏ i ∈ s, (1 + X i) ^ m i) - 1
  have claim (s : Finset ι) : Commutes p σ (F s) ∧
      ∀ j, linear (F s) j = ∑ i ∈ s, (m i : R) * linear (X i) j := by
    induction s using Finset.induction_on with
    | empty =>
      have hz : F ∅ = 0 := by simp [F]
      rw [hz]
      refine ⟨⟨map_zero _, ?_⟩, by simp [linear]⟩
      rw [map_zero, ← substAlgHom_apply (hasSubst_of_constantCoeff_zero (power_tangent p).constant),
        map_zero, add_zero, one_pow, sub_self]
    | @insert i s hi ih =>
      have he : F (insert i s) = torusAdd (power (m i) i) (F s) := by
        apply add_left_cancel (a := 1)
        unfold F
        rw [one_add_torusAdd, power, add_sub_cancel, add_sub_cancel, add_sub_cancel,
          Finset.prod_insert hi]
      have hc : Commutes p σ (power (m i) i) := (Commutes.coord p σ i).pow (m i)
      rw [he]
      refine ⟨hc.add ih.1, fun j => ?_⟩
      rw [linear_torusAdd hc.constant ih.1.constant, ih.2, Finset.sum_insert hi,
        power, linear_pow_sub_one (constantCoeff_X _)]
  refine ⟨(claim Finset.univ).1, fun j => ?_⟩
  simpa [F, linear, coeff_index_single_X] using (claim Finset.univ).2 j

section Factor
variable [Fact p.Prime] [IsAdicComplete (Ideal.span {(p : R)}) R]

/-- Congruence of the tangent row modulo `p^n` lifts to an exact factorization
of the character as an ordinary monomial times the `p^n`-th power of a character. -/
theorem Commutes.factor (hf : Commutes p σ f) (reg : IsLeftRegular (p : R))
    (hs : ∀ a, (p : R) ∣ σ a - a ^ p) (n : ℕ) (m : ι → ℕ)
    (hm : ∀ i, (p : R) ^ n ∣ linear f i - m i) :
    ∃ g : MvPowerSeries ι R, Commutes p σ g ∧
      1 + f = (∏ i, (1 + X i) ^ m i) * (1 + g) ^ (p ^ n) := by
  choose b hb using fun i => dvd_def.mp (hm i)
  have hfix (i : ι) : σ (b i) = b i := by
    apply reg.pow n
    calc
      (p : R) ^ n * σ (b i) = σ ((p : R) ^ n * b i) := by rw [map_mul, map_pow, map_natCast]
      _ = (p : R) ^ n * b i := by rw [← hb, map_sub, hf.fixed reg, map_natCast]
  obtain ⟨g, hg, hl⟩ := (existsUnique_of_fixed reg hs b hfix).exists
  obtain ⟨ht, ht'⟩ := natural_row p σ m
  have he := hf.ext (ht.add (hg.pow (p ^ n))) reg (by
    intro i
    rw [linear_torusAdd ht.constant (hg.pow _).constant, ht', linear_pow_sub_one hg.constant,
      hl, Nat.cast_pow, ← hb, add_sub_cancel])
  exact ⟨g, hg, by rw [he, one_add_torusAdd, add_sub_cancel, add_sub_cancel]⟩

/-- The torsion formula for every specialization of the formal series ring,
including the universal quotient cut out by `(1+Xᵢ)^(p^n)=1`. -/
theorem Commutes.torsion (hf : Commutes p σ f) (reg : IsLeftRegular (p : R))
    (hs : ∀ a, (p : R) ∣ σ a - a ^ p) (n : ℕ) (m : ι → ℕ)
    (hm : ∀ i, (p : R) ^ n ∣ linear f i - m i)
    {S : Type*} [CommRing S] (φ : MvPowerSeries ι R →+* S)
    (ht : ∀ i, (1 + φ (X i)) ^ (p ^ n) = 1) :
    1 + φ f = ∏ i, (1 + φ (X i)) ^ m i := by
  obtain ⟨g, hg, he⟩ := hf.factor reg hs n m hm
  rw [← map_one φ, ← map_add, he, map_mul, map_pow, map_add, map_one,
    hg.map_power_torsion reg φ ht, mul_one, map_prod]
  simp only [map_pow, map_add, map_one]

/-- In particular, the formula holds for convergent power series evaluation. -/
theorem Commutes.torsion_eval₂ [UniformSpace R] [IsUniformAddGroup R] [IsTopologicalRing R]
    (hf : Commutes p σ f) (reg : IsLeftRegular (p : R))
    (hs : ∀ a, (p : R) ∣ σ a - a ^ p) (n : ℕ) (m : ι → ℕ)
    (hm : ∀ i, (p : R) ^ n ∣ linear f i - m i)
    {S : Type*} [CommRing S] [UniformSpace S] [IsTopologicalRing S] [IsUniformAddGroup S]
    [CompleteSpace S] [T2Space S] [IsLinearTopology S S] {φ : R →+* S} (hφ : Continuous φ)
    {x : ι → S} (hx : HasEval x) (ht : ∀ i, (1 + x i) ^ (p ^ n) = 1) :
    1 + eval₂ φ x f = ∏ i, (1 + x i) ^ m i := by
  simpa only [coe_eval₂Hom, eval₂_X] using hf.torsion reg hs n m hm (eval₂Hom hφ hx)
    (by simpa only [coe_eval₂Hom, eval₂_X] using ht)

end Factor

/-- Over the unramified local base, all the digits exist and work simultaneously
on every `p^n`-torsion specialization. No algebraic closure assumption is needed. -/
theorem Commutes.torsion_exponents [hprime : Fact p.Prime] [IsLocalRing R] [IsDomain R]
    [CharZero R] [IsAdicComplete (maximalIdeal R) R]
    (hp : maximalIdeal R = Ideal.span {(p : R)}) (τ : R ≃+* R)
    (hτ : ∀ a, residue R (τ a) = residue R a ^ p) (hf : Commutes p τ.toRingHom f) (n : ℕ) :
    ∃ m : ι → ℕ, (∀ i, m i < p ^ n) ∧ (∀ i, (p : R) ^ n ∣ linear f i - m i) ∧
      ∀ {S : Type*} [CommRing S] (φ : MvPowerSeries ι R →+* S),
        (∀ i, (1 + φ (X i)) ^ (p ^ n) = 1) → 1 + φ f = ∏ i, (1 + φ (X i)) ^ m i := by
  have : IsAdicComplete (Ideal.span {(p : R)}) R := hp ▸ inferInstanceAs
    (IsAdicComplete (maximalIdeal R) R)
  have reg : IsLeftRegular (p : R) := fun _ _ h =>
    mul_left_cancel₀ (Nat.cast_ne_zero.mpr hprime.out.ne_zero) h
  choose m hm hd using fun i => exists_nat_approx_of_fixed hp τ hτ (hf.fixed reg i) n
  refine ⟨m, hm, hd, fun {_} _ φ ht => hf.torsion reg (fun a => ?_) n m hd φ ht⟩
  rw [← Ideal.mem_span_singleton, ← hp, ← residue_eq_zero_iff, map_sub, map_pow]
  exact sub_eq_zero.mpr (hτ a)

end
end TorsionFields.Rigidity.Centralizer
