import Research.CentralizerJet

/-! Twisted centralizers of multiplication by `p` on a formal torus. -/
namespace TorsionFields.Rigidity.Centralizer

open MvPowerSeries

noncomputable section

variable {ι κ R : Type*} [CommRing R] {p : ℕ} {σ : R →+* R}
  {f g : MvPowerSeries ι R}

/-- One coordinate of a map fixing the origin and commuting with the semilinear lift. -/
structure Commutes (p : ℕ) (σ : R →+* R) (f : MvPowerSeries ι R) : Prop where
  constant : constantCoeff f = 0
  equation : (f.map σ).subst (power p) = (1 + f) ^ p - 1

private lemma power_lift [Fact p.Prime] (hs : ∀ a, (p : R) ∣ σ a - a ^ p) :
    Chart.Lift p σ (power (ι := ι) p) where
  toTangent := power_tangent p
  scalars := hs
  coordinates i d := by
    by_cases hu : IsUnit (p : R)
    · exact hu.dvd
    let I := Ideal.span {(p : R)}
    let q := Ideal.Quotient.mk I
    let : CharP (R ⧸ I) p := CharP.quotient R p hu
    have zero (x : R) : q x = 0 ↔ (p : R) ∣ x :=
      Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
    have hp := expChar_ne_zero (R ⧸ I) p
    rw [← zero, ← coeff_map, power, map_sub, map_sub (map q), map_pow, map_add, map_one,
      ← map_frobenius_expand p hp, map_add, map_one, map_add, map_one, add_sub_cancel_left,
      map_frobenius_expand p hp, map_pow, sub_self, map_zero]

variable [Finite ι]

private lemma linear_defect (p : ℕ) (σ : R →+* R) (hf : constantCoeff f = 0) (i : ι) :
    linear (Chart.defect p σ (power p) f) i =
      (p : R) * σ (linear f i) - (p : R) * linear f i := by
  have h := (power_tangent p).coeff_subst (Finsupp.single i 1) (f.map σ) (by
    intro d hd
    rw [Finsupp.degree_single] at hd
    rw [(Finsupp.degree_eq_zero_iff d).mp (Nat.lt_one_iff.mp hd), coeff_map,
      coeff_zero_eq_constantCoeff_apply, hf, map_zero])
  rw [Finsupp.degree_single, pow_one, coeff_map] at h
  unfold Chart.defect linear
  rw [map_sub, h]
  exact congrArg (_ - ·) (linear_pow_sub_one hf p i)

/-- The linear row descends to the fixed ring. Completeness is not needed here. -/
theorem Commutes.fixed (hf : Commutes p σ f) (reg : IsLeftRegular (p : R)) (i : ι) :
    σ (linear f i) = linear f i := by
  apply reg
  apply sub_eq_zero.mp
  rw [← linear_defect p σ hf.constant, Chart.defect, hf.equation, sub_self, linear, map_zero]

/-- High-degree coefficients are rigid even over a merely separated base. -/
theorem Commutes.ext [IsHausdorff (Ideal.span {(p : R)}) R]
    (hf : Commutes p σ f) (hg : Commutes p σ g) (reg : IsLeftRegular (p : R))
    (hl : ∀ i, linear f i = linear g i) : f = g := by
  ext d
  apply (measure (fun e : ι →₀ ℕ => e.degree)).wf.induction d
  intro e ih
  rcases (show e.degree = 0 ∨ e.degree = 1 ∨ 2 ≤ e.degree by omega) with hz | ho | hh
  · rw [(Finsupp.degree_eq_zero_iff e).mp hz]
    exact hf.constant.trans hg.constant.symm
  · obtain ⟨i, rfl⟩ := single_of_degree_one ho
    exact hl i
  have h := (power_tangent p).coeff_defect_sub σ e hf.constant hg.constant ih
  obtain ⟨k, hk⟩ : ∃ k, e.degree = k + 2 := ⟨e.degree - 2, by omega⟩
  rw [Chart.defect, Chart.defect, hf.equation, hg.equation, sub_self, sub_self,
    sub_self, hk, pow_succ' _ (k + 1), mul_assoc, eq_comm, sub_eq_zero, reg.eq_iff] at h
  suffices ∀ n : ℕ, (p : R) ^ n ∣ coeff e f - coeff e g by
    rw [IsHausdorff.eq_iff_smodEq (I := Ideal.span {(p : R)})]
    simpa only [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, SModEq.sub_mem,
      Ideal.mem_span_singleton] using this
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← h, pow_succ']
    exact mul_dvd_mul (dvd_pow_self _ (Nat.succ_ne_zero k))
      (by simpa only [map_pow, map_natCast] using map_dvd σ ih)

/-- Conversely every fixed row integrates, uniquely, without inverting any factorial. -/
theorem existsUnique_of_fixed [Fact p.Prime] [IsAdicComplete (Ideal.span {(p : R)}) R]
    (reg : IsLeftRegular (p : R)) (hs : ∀ a, (p : R) ∣ σ a - a ^ p)
    (b : ι → R) (hb : ∀ i, σ (b i) = b i) :
    ∃! f : MvPowerSeries ι R, Commutes p σ f ∧ ∀ i, linear f i = b i := by
  let L : Chart.Lift p σ (power (ι := ι) p) := power_lift hs
  let solve (d : ι →₀ ℕ) (hd : 2 ≤ d.degree) (g : MvPowerSeries ι R) :=
    Chart.existsUnique_coefficient reg σ hd (L.dvd_coeff_defect g d)
  let step (d : ι →₀ ℕ) (g : MvPowerSeries ι R) :=
    if hd : 2 ≤ d.degree then (solve d hd g).exists.choose else d.sum fun i n => n • b i
  obtain ⟨f, hf, _⟩ := Chart.existsUnique_series step
  have hz : constantCoeff f = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hf]; simp [step]
  have hl (i : ι) : linear f i = b i := by
    rw [linear, hf]; simp [step]
  have hc : Commutes p σ f := by
    refine ⟨hz, sub_eq_zero.mp ?_⟩
    change Chart.defect p σ (power p) f = 0
    ext d
    rw [map_zero]
    rcases (show d.degree = 0 ∨ d.degree = 1 ∨ 2 ≤ d.degree by omega) with h | h | h
    · rw [(Finsupp.degree_eq_zero_iff d).mp h, coeff_zero_eq_constantCoeff_apply,
        Chart.defect, map_sub, constant_subst L.constant]
      simp [hz]
    · obtain ⟨i, rfl⟩ := single_of_degree_one h
      change linear _ i = 0
      rw [linear_defect p σ hz, hl, hb, sub_self]
    · rw [L.toTangent.coeff_defect_eq_zero_iff σ f hz d, hf]
      simp only [step, dite_eq_left h]
      exact (solve d h (Chart.below d f)).exists.choose_spec
  exact ⟨f, ⟨hc, hl⟩, fun g hg => hg.1.ext hc reg fun i => (hg.2 i).trans (hl i).symm⟩

private lemma power_hasSubst (n : ℕ) : HasSubst (power (ι := ι) (R := R) n) :=
  hasSubst_of_constantCoeff_zero (power_tangent n).constant

lemma Commutes.coord (p : ℕ) (σ : R →+* R) (i : ι) : Commutes p σ (X i) where
  constant := constantCoeff_X i
  equation := by rw [map_X, subst_X (power_hasSubst p), power]

lemma Commutes.add (hf : Commutes p σ f) (hg : Commutes p σ g) :
    Commutes p σ (torusAdd f g) where
  constant := by simp [torusAdd, hf.constant, hg.constant]
  equation := by
    have ha := power_hasSubst (ι := ι) (R := R) p
    rw [one_add_torusAdd, mul_pow]
    unfold torusAdd
    simp only [map_add, map_mul, subst_add ha, subst_mul ha, hf.equation, hg.equation]
    ring

lemma Commutes.pow (hf : Commutes p σ f) (n : ℕ) : Commutes p σ ((1 + f) ^ n - 1) where
  constant := by simp [hf.constant]
  equation := by
    have ha := power_hasSubst (ι := ι) (R := R) p
    rw [map_sub, map_pow, map_add, map_one, ← substAlgHom_apply ha, map_sub, map_pow,
      map_add, map_one, substAlgHom_apply, hf.equation, add_sub_cancel, add_sub_cancel,
      ← pow_mul, ← pow_mul, Nat.mul_comm]

lemma Commutes.comp [Finite κ] (hf : Commutes p σ f)
    {a : ι → MvPowerSeries κ R} (ha : ∀ i, Commutes p σ (a i)) :
    Commutes p σ (f.subst a) where
  constant := by rw [constant_subst (fun i => (ha i).constant), hf.constant]
  equation := by
    have hs := hasSubst_of_constantCoeff_zero (fun i => (ha i).constant)
    rw [map_subst hs, subst_comp_subst_apply (hs.map σ) (power_hasSubst p)]
    have he (i : ι) : ((a i).map σ).subst (power p) = (power (R := R) p i).subst a := by
      rw [(ha i).equation, power, ← substAlgHom_apply hs, map_sub, map_pow,
        map_add, map_one, substAlgHom_X]
    rw [funext he, ← subst_comp_subst_apply (power_hasSubst p) hs, hf.equation,
      ← substAlgHom_apply hs, map_sub, map_pow, map_add, map_one, substAlgHom_apply]

variable [IsHausdorff (Ideal.span {(p : R)}) R]

/-- In fact the whole series, not just its linear row, descends. -/
theorem Commutes.map_fixed (hf : Commutes p σ f) (reg : IsLeftRegular (p : R)) :
    f.map σ = f := by
  have hm : Commutes p σ (f.map σ) := by
    refine ⟨by simp [hf.constant], ?_⟩
    have he := congrArg (MvPowerSeries.map σ) hf.equation
    rw [map_subst (power_hasSubst p), map_sub, map_pow, map_add, map_one] at he
    simpa only [power, map_sub, map_pow, map_add, map_one, map_X] using! he
  exact hm.ext hf reg fun i => (coeff_map ..).trans (hf.fixed reg i)

/-- Multiplication by every natural number commutes with the untwisted series. -/
theorem Commutes.subst_power (hf : Commutes p σ f) (reg : IsLeftRegular (p : R)) (n : ℕ) :
    f.subst (power n) = (1 + f) ^ n - 1 := by
  have ha (i : ι) : Commutes p σ (power n i) := (Commutes.coord p σ i).pow n
  apply (hf.comp ha).ext (hf.pow n) reg
  intro i
  rw [linear_pow_sub_one hf.constant, linear, (power_tangent n).coeff_subst]
  · rw [Finsupp.degree_single, pow_one]; rfl
  · intro d hd
    rw [Finsupp.degree_single] at hd
    rw [(Finsupp.degree_eq_zero_iff d).mp (Nat.lt_one_iff.mp hd)]
    exact hf.constant

/-- Multiplicativity after substitution of two arbitrary commuting families. -/
theorem Commutes.subst_torusAdd [Finite κ] (hf : Commutes p σ f) (reg : IsLeftRegular (p : R))
    {a b : ι → MvPowerSeries κ R} (ha : ∀ i, Commutes p σ (a i))
    (hb : ∀ i, Commutes p σ (b i)) :
    f.subst (fun i => torusAdd (a i) (b i)) = torusAdd (f.subst a) (f.subst b) := by
  let := Fintype.ofFinite ι
  have hc (i : ι) := (ha i).add (hb i)
  apply (hf.comp hc).ext ((hf.comp ha).add (hf.comp hb)) reg
  intro j
  rw [linear_torusAdd (hf.comp ha).constant (hf.comp hb).constant,
    linear_subst (fun i => (hc i).constant) hf.constant,
    linear_subst (fun i => (ha i).constant) hf.constant,
    linear_subst (fun i => (hb i).constant) hf.constant, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [linear_torusAdd (ha i).constant (hb i).constant, mul_add]

/-- Formal group law on two independent copies of the alphabet. -/
theorem Commutes.multiplicative (hf : Commutes p σ f) (reg : IsLeftRegular (p : R)) :
    1 + f.subst (fun i => (X (.inl i) + X (.inr i) + X (.inl i) * X (.inr i) :
        MvPowerSeries (ι ⊕ ι) R)) =
      (1 + f.subst (fun i => X (.inl i))) * (1 + f.subst (fun i => X (.inr i))) := by
  exact (congrArg (1 + ·) (hf.subst_torusAdd reg
    (fun i => Commutes.coord p σ (Sum.inl i : ι ⊕ ι))
    (fun i => Commutes.coord p σ (Sum.inr i : ι ⊕ ι)))).trans (one_add_torusAdd _ _)

end
end TorsionFields.Rigidity.Centralizer
