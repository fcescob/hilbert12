import Research.Chart

/-! First-order calculus in torus coordinates, over an arbitrary coefficient ring. -/
namespace TorsionFields.Rigidity.Centralizer

open MvPowerSeries

noncomputable section

variable {ι κ R : Type*} [CommRing R]

/-- The tangent row of a single formal function. -/
def linear (f : MvPowerSeries ι R) (i : ι) : R := coeff (Finsupp.single i 1) f

/-- Multiplication written in parameters `X = u - 1`. -/
def torusAdd (x y : R) : R := x + y + x * y

lemma one_add_torusAdd (x y : R) : 1 + torusAdd x y = (1 + x) * (1 + y) := by
  unfold torusAdd
  ring

/-- Coordinatewise multiplication by `n` on the formal torus. -/
def power (n : ℕ) (i : ι) : MvPowerSeries ι R := (1 + X i) ^ n - 1

lemma single_of_degree_one {d : ι →₀ ℕ} (h : d.degree = 1) : ∃ i, d = Finsupp.single i 1 := by
  have hd : d ≠ 0 := by intro hd; simp [hd] at h
  obtain ⟨i, hi⟩ := d.support_nonempty_iff.mpr hd
  obtain ⟨e, rfl⟩ := le_iff_exists_add'.mp
    (show Finsupp.single i 1 ≤ d by simpa [Nat.one_le_iff_ne_zero] using hi)
  simp only [map_add, Finsupp.degree_single, Nat.add_eq_right] at h
  exact ⟨i, by rw [(Finsupp.degree_eq_zero_iff e).mp h, zero_add]⟩

lemma linear_mul {f : MvPowerSeries ι R} (hf : constantCoeff f = 0)
    (g : MvPowerSeries ι R) (i : ι) : linear (f * g) i = linear f i * constantCoeff g := by
  have h : 1 + 1 ≤ (f * (g - C (constantCoeff g))).order :=
    (add_le_add (one_le_order_iff_constCoeff_eq_zero.mpr hf)
      (one_le_order_iff_constCoeff_eq_zero.mpr (by simp))).trans le_order_mul
  have hz : coeff (Finsupp.single i 1) (f * (g - C (constantCoeff g))) = 0 :=
    coeff_of_lt_order (lt_of_lt_of_le (by simp; exact_mod_cast Nat.lt_succ_self 1) h)
  rw [mul_sub, map_sub, coeff_mul_C, sub_eq_zero] at hz
  exact hz

lemma linear_torusAdd {f g : MvPowerSeries ι R} (hf : constantCoeff f = 0)
    (hg : constantCoeff g = 0) (i : ι) :
    linear (torusAdd f g) i = linear f i + linear g i := by
  have h := linear_mul hf g i
  simp only [linear, hg, mul_zero] at h
  simp only [linear, torusAdd, map_add, h, add_zero]

lemma linear_pow_sub_one {f : MvPowerSeries ι R} (hf : constantCoeff f = 0) (n : ℕ) (i : ι) :
    linear ((1 + f) ^ n - 1) i = (n : R) * linear f i := by
  induction n with
  | zero => simp [linear]
  | succ n ih =>
    have he : (1 + f) ^ (n + 1) - 1 = torusAdd ((1 + f) ^ n - 1) f := by
      rw [pow_succ, sub_eq_iff_eq_add, add_comm (torusAdd _ _), one_add_torusAdd,
        add_sub_cancel]
    rw [he, linear_torusAdd (by simp [hf]) hf, ih, Nat.cast_succ, add_mul, one_mul]

lemma power_tangent (n : ℕ) : Chart.Tangent n (power (ι := ι) (R := R) n) where
  constant i := by simp [power]
  linear i := by
    classical
    ext d
    rw [coeff_homogeneousComponent, map_smul, smul_eq_mul]
    split
    · obtain ⟨j, rfl⟩ := single_of_degree_one ‹d.degree = 1›
      exact linear_pow_sub_one (constantCoeff_X i) n j
    · rw [coeff_X, ite_eq_right, mul_zero]
      rintro rfl
      simp_all only [Finsupp.degree_single, not_true_eq_false]

/-- The augmentation ideal is generated algebraically by the variables.
This induction principle requires no continuity assumption on a target map. -/
lemma augmentation_induction [Finite ι] {P : MvPowerSeries ι R → Prop}
    (hz : P 0) (hadd : ∀ f g, P f → P g → P (f + g)) (hx : ∀ i g, P (X i * g))
    {f : MvPowerSeries ι R} (hf : constantCoeff f = 0) : P f := by
  classical
  let := Fintype.ofFinite ι
  suffices ∀ (s : Finset ι) (g : MvPowerSeries ι R),
      (∀ d : ι →₀ ℕ, (∀ i ∈ s, d i = 0) → coeff d g = 0) → P g by
    apply this Finset.univ f
    intro d hd
    rw [show d = 0 from Finsupp.ext fun i => hd i (Finset.mem_univ _)]
    exact hf
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro g hg
    rw [show g = 0 from MvPowerSeries.ext fun d => (hg d (by simp)).trans (map_zero _).symm]
    exact hz
  | @insert i s _ ih =>
    intro g hg
    let k : MvPowerSeries ι R := fun d => if d i = 0 then coeff d g else 0
    have hk (d : ι →₀ ℕ) : coeff d k = if d i = 0 then coeff d g else 0 := rfl
    have hdiv : X i ∣ g - k := X_dvd_iff.mpr fun d hd => by rw [map_sub, hk, ite_eq_left hd, sub_self]
    obtain ⟨l, hl⟩ := hdiv
    rw [sub_eq_iff_eq_add.mp hl]
    apply hadd _ _ (hx i l)
    apply ih
    intro d hd
    rw [hk]
    split
    · apply hg
      simpa only [Finset.forall_mem_insert] using And.intro ‹d i = 0› hd
    · rfl

variable [Finite ι]

lemma map_eq_zero_of_variables {S : Type*} [CommRing S] (φ : MvPowerSeries ι R →+* S)
    (hφ : ∀ i, φ (X i) = 0) {f : MvPowerSeries ι R} (hf : constantCoeff f = 0) : φ f = 0 := by
  refine augmentation_induction (P := fun g => φ g = 0) (map_zero _) ?_ ?_ hf
  · intro g k hg hk; rw [map_add, hg, hk, add_zero]
  · intro i g; rw [map_mul, hφ, zero_mul]

lemma constant_subst {a : ι → MvPowerSeries κ R} (ha : ∀ i, constantCoeff (a i) = 0)
    (f : MvPowerSeries ι R) : constantCoeff (f.subst a) = constantCoeff f := by
  have hs := hasSubst_of_constantCoeff_zero ha
  have h := constantCoeff_subst_eq_zero hs ha (f := f - C (constantCoeff f)) (by simp)
  rwa [subst_sub hs, subst_C, map_sub, constantCoeff_C, sub_eq_zero] at h

omit [Finite ι] in
/-- The chain rule at the origin, for any two alphabets. -/
lemma linear_subst [Fintype ι] {a : ι → MvPowerSeries κ R} (ha : ∀ i, constantCoeff (a i) = 0)
    {f : MvPowerSeries ι R} (hf : constantCoeff f = 0) (j : κ) :
    linear (f.subst a) j = ∑ i, linear f i * linear (a i) j := by
  classical
  have hs := hasSubst_of_constantCoeff_zero ha
  refine augmentation_induction (P := fun g => linear (g.subst a) j =
    ∑ i, linear g i * linear (a i) j) ?_ ?_ ?_ hf
  · rw [← substAlgHom_apply hs, map_zero]
    simp [linear]
  · intro g k hg hk
    simp only [linear] at hg hk ⊢
    rw [subst_add hs, map_add, hg, hk]
    simp only [map_add, add_mul, Finset.sum_add_distrib]
  · intro i g
    rw [subst_mul hs, subst_X hs, linear_mul (ha i), constant_subst ha]
    simp only [linear_mul (constantCoeff_X i)]
    simp [linear, coeff_index_single_X, mul_comm]

end
end TorsionFields.Rigidity.Centralizer
