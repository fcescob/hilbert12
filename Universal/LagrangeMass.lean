import Universal.Budget
import Universal.CoordinateCoding

noncomputable section
namespace TorsionFields.Budget
open Module NumberField Polynomial Finset CoordinateCoding
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {x : K}

private def gap {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → ℂ) (i : ι) : ℝ :=
  ∏ j ∈ univ.erase i, ‖v j - v i‖

private lemma gap_nonneg {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → ℂ) (i : ι) :
    0 ≤ gap v i := prod_nonneg fun _ _ => norm_nonneg _

/-- The product over all ordered pairs is the absolute discriminant of the
power basis, a nonzero integer. -/
private lemma one_le_prod_gap {θ : K} (hint : IsIntegral ℤ θ)
    (hgen : IntermediateField.adjoin ℚ ({θ} : Set K) = ⊤) :
    1 ≤ ∏ φ : K →+* ℂ, gap (fun ψ => ψ θ) φ := by
  let b := PowerBasis.ofAdjoinSimpleEqTop (Algebra.IsIntegral.isIntegral (R := ℚ) θ) hgen
  have hb : b.gen = θ := PowerBasis.ofAdjoinSimpleEqTop_gen _ _
  have hi : IsIntegral ℤ (Algebra.discr ℚ b.basis) := by
    apply Algebra.discr_isIntegral
    intro i
    rw [b.basis_eq_pow, hb]
    exact hint.pow _
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  have hn : z ≠ 0 := by
    intro h
    apply Algebra.discr_not_zero_of_basis ℚ b.basis
    rw [← hz, h, map_zero]
  have hl : 1 ≤ ‖algebraMap ℚ ℂ (Algebra.discr ℚ b.basis)‖ := by
    rw [← hz, eq_intCast, map_intCast, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hn
  let e : Fin b.dim ≃ (K →+* ℂ) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Embeddings.card, b.finrank])
  let f := e.trans (RingHom.equivRatAlgHom K ℂ)
  refine hl.trans_eq ?_
  rw [Algebra.discr_powerBasis_eq_prod'' ℚ ℂ b f,
    prod_prod_Ioi_mul_eq_prod_prod_off_diag (fun i j => f i b.gen - f j b.gen)]
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_prod, hb]
  refine Fintype.prod_equiv e _ _ fun i => ?_
  unfold gap
  exact Finset.prod_equiv e (by simp) fun _ _ => rfl

/-- Split out the row and column of `i` before bounding the remaining
ordered pairs. Taking the square root counts each remaining pair once. -/
private lemma one_le_gap_mul_pow {ι : Type} [Fintype ι] [DecidableEq ι]
    {v : ι → ℂ} {H : ℝ} (hv : ∀ j, ‖v j‖ ≤ H) (hfull : 1 ≤ ∏ j, gap v j) (i : ι) :
    1 ≤ gap v i * (2 * H) ^ ((Fintype.card ι - 1) * (Fintype.card ι - 1 - 1) / 2) := by
  let n := Fintype.card ι - 1
  have hH := (norm_nonneg _).trans (hv i)
  have hrow (j : ι) (hj : j ∈ univ.erase i) :
      gap v j ≤ ‖v j - v i‖ * (2 * H) ^ (n - 1) := by
    have hij : i ∈ univ.erase j := mem_erase.mpr ⟨(mem_erase.mp hj).1.symm, mem_univ _⟩
    rw [gap, ← mul_prod_erase _ _ hij, norm_sub_rev (v i) (v j)]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc
      _ ≤ ∏ _ ∈ (univ.erase j).erase i, 2 * H := by
        refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k _ => ?_
        rw [two_mul]
        exact (norm_sub_le _ _).trans (add_le_add (hv k) (hv j))
      _ = _ := by
        rw [prod_const, card_erase_of_mem hij, card_erase_of_mem (mem_univ j), card_univ]
  apply (one_le_sq_iff₀ (mul_nonneg (gap_nonneg v i) (by positivity))).mp
  rw [← mul_prod_erase _ _ (mem_univ i)] at hfull
  refine hfull.trans ?_
  calc
    _ ≤ gap v i * ∏ j ∈ univ.erase i, (‖v j - v i‖ * (2 * H) ^ (n - 1)) :=
      mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun j _ => gap_nonneg v j) hrow) (gap_nonneg v i)
    _ = _ := by
      rw [prod_mul_distrib, prod_const, card_erase_of_mem (mem_univ i), card_univ,
        ← pow_mul, mul_pow (gap v i), ← pow_mul, Nat.div_mul_cancel n.even_mul_pred_self.two_dvd,
        Nat.mul_comm (n - 1) n, ← mul_assoc, sq (gap v i)]
      rfl

private lemma mass_nonneg (p : ℂ[X]) : 0 ≤ mass p := sum_nonneg fun _ _ => norm_nonneg _

private lemma mass_C_mul_le (a : ℂ) (p : ℂ[X]) : mass (C a * p) ≤ ‖a‖ * mass p := by
  unfold mass
  simp_rw [coeff_C_mul, norm_mul]
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_le_mass p _) (norm_nonneg _)

private lemma mass_X_mul_le (p : ℂ[X]) : mass (X * p) ≤ mass p := by
  change (X * p).sum (fun _ z => ‖z‖) ≤ _
  rw [sum_over_range _ (fun _ => norm_zero), sum_range_succ']
  simp only [coeff_X_mul, coeff_X_mul_zero, norm_zero, add_zero]
  exact sum_le_mass _ _

private lemma mass_linear_mul_le (a : ℂ) (p : ℂ[X]) :
    mass ((X - C a) * p) ≤ (1 + ‖a‖) * mass p := by
  rw [sub_mul, add_mul, one_mul]
  calc
    _ ≤ ∑ j ∈ (X * p - C a * p).support, (‖(X * p).coeff j‖ + ‖(C a * p).coeff j‖) := by
      refine sum_le_sum fun j _ => ?_
      rw [coeff_sub]
      exact norm_sub_le _ _
    _ ≤ _ := by
      rw [sum_add_distrib]
      exact add_le_add ((sum_le_mass _ _).trans (mass_X_mul_le p))
        ((sum_le_mass _ _).trans (mass_C_mul_le a p))

/-- Multiplication by one basis factor, with its denominator cleared using
θ = Dx. The numerator has mass at most D + |ψ(θ)|. -/
private lemma mass_factor_le (A : Data x) (φ ψ : K →+* ℂ) (h : ψ ≠ φ) (p : ℂ[X]) :
    mass (Lagrange.basisDivisor (φ x) (ψ x) * p) * ‖ψ (A.D * x) - φ (A.D * x)‖ ≤
      2 * A.H * mass p := by
  have hne : φ x - ψ x ≠ 0 := sub_ne_zero.mpr fun he =>
    h.symm (primitive_inj A.gen (mem_univ φ) (mem_univ ψ) he)
  have hnum : (A.D : ℝ) * (1 + ‖ψ x‖) ≤ 2 * A.H := by
    have hp := A.house ψ
    rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast] at hp
    rw [mul_add, mul_one, two_mul]
    exact add_le_add (by exact_mod_cast A.HD) hp
  rw [norm_sub_rev, map_mul, map_mul, map_natCast, map_natCast, ← mul_sub, norm_mul,
    Complex.norm_natCast, Lagrange.basisDivisor, mul_assoc]
  calc
    _ ≤ (‖(φ x - ψ x)⁻¹‖ * ((1 + ‖ψ x‖) * mass p)) * (A.D * ‖φ x - ψ x‖) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (mass_C_mul_le _ _).trans
        (mul_le_mul_of_nonneg_left (mass_linear_mul_le _ _) (norm_nonneg _))
    _ = A.D * (1 + ‖ψ x‖) * mass p := by
      rw [norm_inv, mul_comm (A.D : ℝ) ‖φ x - ψ x‖, mul_mul_mul_comm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne), one_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hnum (mass_nonneg p)

private lemma mass_prod_le (A : Data x) (φ : K →+* ℂ) (s : Finset (K →+* ℂ)) (h : φ ∉ s) :
    mass (∏ ψ ∈ s, Lagrange.basisDivisor (φ x) (ψ x)) *
      (∏ ψ ∈ s, ‖ψ (A.D * x) - φ (A.D * x)‖) ≤ (2 * (A.H : ℝ)) ^ s.card := by
  induction s using Finset.induction_on with
  | empty =>
    have he : mass 1 = 1 := by
      change (1 : ℂ[X]).sum (fun _ z => ‖z‖) = 1
      rw [sum_over_range _ (fun _ => norm_zero)]
      simp
    simp [he]
  | @insert ψ s hψ ih =>
    rw [prod_insert hψ, prod_insert hψ, ← mul_assoc, card_insert_of_notMem hψ, pow_succ']
    have hne : ψ ≠ φ := fun he => h (he ▸ mem_insert_self ψ s)
    refine (mul_le_mul_of_nonneg_right (mass_factor_le A φ ψ hne _)
      (prod_nonneg fun _ _ => norm_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (ih fun hm => h (mem_insert_of_mem hm)) (by positivity)

private lemma mass_basis_le (A : Data x) (φ : K →+* ℂ) :
    mass (Lagrange.basis univ (fun ψ : K →+* ℂ => ψ x) φ) ≤
      (2 * (A.H : ℝ)) ^ (finrank ℚ K * (finrank ℚ K - 1) / 2) := by
  have hD : (A.D : ℚ) ≠ 0 := by exact_mod_cast A.Dpos.ne'
  have hgen : IntermediateField.adjoin ℚ ({(A.D : K) * x} : Set K) = ⊤ := by
    simpa only [map_natCast, mul_comm] using
      (IntermediateField.adjoin_simple_mul_algebraMap x (A.D : ℚ) hD).trans A.gen
  let v (ψ : K →+* ℂ) := ψ (A.D * x)
  let n := finrank ℚ K - 1
  have hg := one_le_gap_mul_pow A.house (one_le_prod_gap A.integral hgen) φ
  rw [Embeddings.card] at hg
  let P := Lagrange.basis univ (fun ψ : K →+* ℂ => ψ x) φ
  have hp : mass P * gap v φ ≤ (2 * (A.H : ℝ)) ^ n := by
    have h := mass_prod_le A φ (univ.erase φ) (notMem_erase _ _)
    rw [card_erase_of_mem (mem_univ φ), card_univ, Embeddings.card] at h
    exact h
  have hd : n + 1 = finrank ℚ K := Nat.sub_add_cancel (Module.finrank_pos (R := ℚ) (M := K))
  have hexp : n + n * (n - 1) / 2 = finrank ℚ K * (finrank ℚ K - 1) / 2 := by
    simpa only [hd, Nat.reduceAdd, Nat.choose_one_right, Nat.choose_two_right] using
      (Nat.choose_succ_succ' n 1).symm
  calc
    _ ≤ mass P * (gap v φ * (2 * (A.H : ℝ)) ^ (n * (n - 1) / 2)) :=
      le_mul_of_one_le_right (mass_nonneg P) hg
    _ = mass P * gap v φ * (2 * (A.H : ℝ)) ^ (n * (n - 1) / 2) := (mul_assoc ..).symm
    _ ≤ _ := by
      rw [← hexp, pow_add]
      exact mul_le_mul_of_nonneg_right hp (by positivity)

/-- The total coefficient ℓ¹ mass of the Lagrange basis at the conjugates of
`x` is bounded by the interpolation constant in the quantitative level test. -/
theorem lagMass_le (A : Data x) : lagMass x ≤ (A.Cx : ℝ) := by
  calc
    _ ≤ ∑ _ : K →+* ℂ, (2 * (A.H : ℝ)) ^ (finrank ℚ K * (finrank ℚ K - 1) / 2) :=
      sum_le_sum fun φ _ => mass_basis_le A φ
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, card_univ, Embeddings.card, Data.Cx]
      push_cast
      have hd : 1 ≤ (A.D : ℝ) := by exact_mod_cast Nat.succ_le_of_lt A.Dpos
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity)
        (one_le_pow₀ hd)) (by positivity)

end TorsionFields.Budget
