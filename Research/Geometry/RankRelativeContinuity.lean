import Research.Geometry.RankRayContinuity

/-! Passing from ray continuity to the split tuple topology for characters
with values in an ultrametric extension of the rational completion. -/
noncomputable section
namespace TorsionFields.Geometry.RankTest
open Hilbert12 NumberField Filter ConductorPower Multiplicative IsUltrametricDist
open scoped Classical Topology

variable {F : Type*} [NormedField F] [IsUltrametricDist F]

private lemma norm_eq_of_close {a b : F} (h : ‖a - b‖ < ‖b‖) : ‖a‖ = ‖b‖ := by
  rw [sub_eq_add_neg, ← norm_neg b] at h
  exact (norm_eq_of_add_norm_lt_max (h.trans_le (le_max_right _ _))).trans (norm_neg b)

private lemma pow_close_le {a : F} (ha : ‖a - 1‖ < 1) (r : ℕ) :
    ‖a ^ r - 1‖ ≤ ‖a - 1‖ := by
  have hu : ‖a‖ = 1 := (norm_eq_of_close (b := 1) (by rwa [norm_one])).trans norm_one
  rw [← geom_sum_mul, norm_mul]
  apply mul_le_of_le_one_left (norm_nonneg _)
  exact norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => by rw [norm_pow, hu, one_pow]

variable {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] F]

omit [IsUltrametricDist F] in
private lemma norm_cast_padic (F : Type*) [NormedField F] [NormedAlgebra ℚ_[p] F] (n : ℕ) :
    ‖(n : F)‖ = ‖(n : ℚ_[p])‖ := by
  simpa only [map_natCast] using norm_algebraMap' F (n : ℚ_[p])

/-- The geometric sum is congruent to `r` modulo the open unit ball, so it
is a unit of norm one when `r` is prime to `p`. -/
theorem relative_pow_sub_one_coprime (a : F) (ha : ‖a - 1‖ < 1) {r : ℕ} (hr : r.Coprime p) :
    ‖a ^ r - 1‖ = ‖a - 1‖ := by
  have hr' : ‖(r : F)‖ = 1 := (norm_cast_padic (p := p) F r).trans
    (Padic.norm_natCast_eq_one_iff.mpr hr.symm)
  have he : ‖(∑ i ∈ Finset.range r, a ^ i) - (r : F)‖ < ‖(r : F)‖ := by
    rw [hr', ← show (∑ _i ∈ Finset.range r, (1 : F)) = r by simp, ← Finset.sum_sub_distrib]
    exact lt_of_le_of_lt (norm_sum_le_of_forall_le_of_nonneg (norm_nonneg (a - 1))
      (fun i _ => pow_close_le ha i)) ha
  rw [← geom_sum_mul, norm_mul, norm_eq_of_close he, hr', one_mul]

/-- In the binomial expansion the linear term dominates. The quadratic term
uses `p ∣ p.choose 2`, while all higher terms gain an extra factor of `a - 1`. -/
private lemma eq_one_of_pow_p_eq_one_of_close (hp : 2 < p) {a : F}
    (ha : ‖a - 1‖ ≤ (p : ℝ)⁻¹) (h : a ^ p = 1) : a = 1 := by
  by_contra hne
  let x := a - 1
  have hx : 0 < ‖x‖ := norm_sub_pos_iff.mpr hne
  have hx' : ‖x‖ < 1 := ha.trans_lt (inv_lt_one_of_one_lt₀ (by exact_mod_cast
    (Fact.out : p.Prime).one_lt))
  let t (i : ℕ) := x ^ i * (p.choose i : F)
  let s := ((Finset.range (p + 1)).erase 0).erase 1
  have hsum : ∑ i ∈ Finset.range (p + 1), t i = 1 := by
    have he : (x + 1) ^ p = 1 := by rwa [show x + 1 = a from sub_add_cancel _ _]
    simpa only [add_pow, one_pow, mul_one, t] using he
  have htail : (∑ i ∈ s, t i) = -(x * p) := by
    rw [← Finset.add_sum_erase _ _ (show 0 ∈ Finset.range (p + 1) by simp),
      ← Finset.add_sum_erase _ _ (show 1 ∈ (Finset.range (p + 1)).erase 0 by
        simp only [Finset.mem_erase, Finset.mem_range]; omega),
      show t 0 = 1 by simp [t], show t 1 = x * p by simp [t], add_eq_left] at hsum
    exact eq_neg_of_add_eq_zero_right hsum
  have hs : s.Nonempty := ⟨2, by simp only [s, Finset.mem_erase, Finset.mem_range]; omega⟩
  obtain ⟨i, hi, hle⟩ := exists_norm_finsetSum_le_of_nonempty hs t
  rw [htail, norm_neg, norm_mul, norm_cast_padic (p := p) F p, Padic.norm_p] at hle
  have hi' : 2 ≤ i := by simp only [s, Finset.mem_erase] at hi; omega
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi'
  have hlt : ‖t (2 + j)‖ < ‖x‖ ^ 2 := by
    unfold t
    rw [norm_mul, norm_pow, pow_add, mul_assoc]
    apply mul_lt_of_lt_one_right (pow_pos hx _)
    by_cases hj : j = 0
    · rw [hj, pow_zero, one_mul, Nat.add_zero, norm_cast_padic (p := p) F]
      exact Padic.norm_natCast_lt_one_iff.mpr ((Fact.out : p.Prime).dvd_choose_self (by decide) hp)
    · exact lt_of_le_of_lt (mul_le_of_le_one_right (pow_nonneg hx.le _) (norm_natCast_le_one _ _))
        (pow_lt_one₀ hx.le hx' hj)
  rw [pow_two] at hlt
  exact hlt.not_ge ((mul_le_mul_of_nonneg_left ha hx.le).trans hle)

/-- The closed ball of radius `1/p` around one has no nontrivial torsion
for odd `p`, even in a ramified extension. -/
theorem eq_one_of_pow_eq_one_of_close (hp : 2 < p) {a : F} (ha : ‖a - 1‖ ≤ (p : ℝ)⁻¹)
    {n : ℕ} (hn : n ≠ 0) (h : a ^ n = 1) : a = 1 := by
  have hp' := (Fact.out : p.Prime).one_lt
  have ha' : ‖a - 1‖ < 1 := ha.trans_lt (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp'))
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hd : p ∣ n
    · obtain ⟨r, rfl⟩ := hd
      have hr := right_ne_zero_of_mul hn
      apply ih r (lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hr) hp') hr
      rw [pow_mul'] at h
      exact eq_one_of_pow_p_eq_one_of_close hp ((pow_close_le ha' r).trans ha) h
    · have he := relative_pow_sub_one_coprime a ha'
        ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hd).symm
      rw [h, sub_self, norm_zero] at he
      exact sub_eq_zero.mp (norm_eq_zero.mp he.symm)

variable {K D : Type} [Field K] [NumberField K] [Field D] [NumberField D]
  {m : Modulus K} (ι : D →+* ℚ_[p]) (j : Emb K → K →ₐ[ℚ] D)
  (hm : m.finite ≤ Ideal.span {(p : 𝓞 K)}) (hj : Function.Injective j)

include hj in
theorem tendsto_relative_of_raySmall (f : principalRayUnits m →* Fˣ)
    (h : ∀ ε : ℝ, 0 < ε → RaySmall m (fun x => ‖(f x).val - 1‖ < ε))
    (hsmall : ∀ x, ‖(f x).val - 1‖ < 1) :
    Tendsto (fun x => (f x).val) (comap (rayTuple ι j hm) (𝓝 1)) (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  suffices PrimeSmall p (fun x : principalRayUnits m => ‖(f x).val - 1‖ < ε) by
    simpa only [dist_eq_norm_sub] using this.eventually_rayTuple ι j hm hj
  apply primeSmall_of_raySmall (Fact.out : p.Prime) (h ε hε)
  intro x r hr hx
  rwa [map_pow, Units.val_pow_eq_pow_val, relative_pow_sub_one_coprime _ (hsmall x) hr] at hx

omit [IsUltrametricDist F] in
include hj in
theorem tendsto_relative_add_of_raySmall (f : principalRayUnits m →* Multiplicative F)
    (h : ∀ ε : ℝ, 0 < ε → RaySmall m (fun x => ‖(f x).toAdd‖ < ε)) :
    Tendsto f (comap (rayTuple ι j hm) (𝓝 1)) (𝓝 1) := by
  suffices Tendsto (fun x => (f x).toAdd) (comap (rayTuple ι j hm) (𝓝 1)) (𝓝 0) from
    (continuous_ofAdd.tendsto (0 : F)).comp this
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  suffices PrimeSmall p (fun x : principalRayUnits m => ‖(f x).toAdd‖ < ε) by
    simpa only [dist_zero_right] using this.eventually_rayTuple ι j hm hj
  apply primeSmall_of_raySmall (Fact.out : p.Prime) (h ε hε)
  intro x r hr hx
  rwa [map_pow, toAdd_pow, nsmul_eq_mul, norm_mul, norm_cast_padic (p := p) F,
    Padic.norm_natCast_eq_one_iff.mpr hr.symm, one_mul] at hx

#print axioms relative_pow_sub_one_coprime
#print axioms eq_one_of_pow_eq_one_of_close
#print axioms tendsto_relative_of_raySmall
#print axioms tendsto_relative_add_of_raySmall
end TorsionFields.Geometry.RankTest
