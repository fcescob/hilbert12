import Universal.Budget

noncomputable section
namespace TorsionFields.Budget
open Module Finset Polynomial
open scoped Classical

/-- The squared Vandermonde product, indexed by ordered pairs of distinct embeddings. -/
theorem powerBasis_discr_le {F L : Type*} [Field F] [Field L] [Algebra F L]
    [FiniteDimensional F L] [Algebra.IsSeparable F L] [Algebra F ℂ]
    (p : PowerBasis F L) {H : ℝ} (h : ∀ φ : L →ₐ[F] ℂ, ‖φ p.gen‖ ≤ H) :
    ‖algebraMap F ℂ (Algebra.discr F p.basis)‖ ≤
      (2 * H) ^ (finrank F L * (finrank F L - 1)) := by
  let e : Fin p.dim ≃ (L →ₐ[F] ℂ) := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, AlgHom.card, p.finrank])
  rw [Algebra.discr_powerBasis_eq_prod'' F ℂ p e,
    prod_prod_Ioi_mul_eq_prod_prod_off_diag (fun i j => e i p.gen - e j p.gen)]
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_prod]
  calc
    _ ≤ ∏ i : Fin p.dim, ∏ _j ∈ ({i}ᶜ : Finset _), 2 * H := by
      refine prod_le_prod₀ (fun _ _ => prod_nonneg fun _ _ => norm_nonneg _) fun i _ => ?_
      refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
      rw [two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (h (e j)) (h (e i)))
    _ = _ := by
      rw [p.finrank, Nat.mul_comm, pow_mul]
      simp [Finset.card_compl]

variable {K : Type} [Field K] [NumberField K] {x : K}

/-- Reduction modulo the integral minimal polynomial keeps the degree below `[K : ℚ]`.
Replacing the generator `D*x` by `x` only multiplies the coefficients by integers. -/
private lemma mem_span_of_mem_scaled_adjoin (p : PowerBasis ℚ K) (hp : IsIntegral ℤ p.gen)
    {D : ℕ} (hg : p.gen = (D : K) * x) {y : K}
    (hy : y ∈ Algebra.adjoin ℤ ({p.gen} : Set K)) :
    y ∈ Submodule.span ℤ (Set.range fun i : Fin p.dim => x ^ i.val) := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hy
  obtain ⟨f, hf⟩ := (aeval p.gen).mem_range.mp hy
  have hm := hp.mem_span_pow (y := y) ⟨f, hf.symm⟩
  have hn := p.natDegree_minpoly
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hp,
    (minpoly.monic hp).natDegree_map] at hn
  rw [hn] at hm
  let M := Submodule.span ℤ (Set.range fun i : Fin p.dim => x ^ i.val)
  have hspan : Submodule.span ℤ (Set.range fun i : Fin p.dim => p.gen ^ i.val) ≤ M := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    change p.gen ^ i.val ∈ M
    have hi : x ^ i.val ∈ M := Submodule.subset_span ⟨i, rfl⟩
    simpa only [hg, mul_pow, zsmul_eq_mul, Int.cast_pow, Int.cast_natCast] using
      M.smul_mem ((D : ℤ) ^ i.val) hi
  exact hspan hm

/-- The absolute discriminant of the integral power basis of `D*x` clears every
algebraic integer in the `x`-basis and is bounded solely in terms of the house and degree. -/
theorem Data.exists_clears_le (A : Data x) : ∃ a : ℕ, Clears x a ∧ a ≤ A.denBound := by
  have hgen : IntermediateField.adjoin ℚ ({(A.D : K) * x} : Set K) = ⊤ := by
    have hD : (A.D : ℚ) ≠ 0 := by exact_mod_cast A.Dpos.ne'
    simpa only [map_natCast, mul_comm x, A.gen] using
      IntermediateField.adjoin_simple_mul_algebraMap x (A.D : ℚ) hD
  let p := PowerBasis.ofAdjoinSimpleEqTop (Algebra.IsIntegral.isIntegral (R := ℚ) _) hgen
  have hg : p.gen = (A.D : K) * x := PowerBasis.ofAdjoinSimpleEqTop_gen _ _
  have hp : IsIntegral ℤ p.gen := hg.symm ▸ A.integral
  have hd : IsIntegral ℤ (Algebra.discr ℚ p.basis) := by
    apply Algebra.discr_isIntegral
    intro i
    rw [p.basis_eq_pow]
    exact hp.pow _
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hd
  have ha0 : a ≠ 0 := by
    intro h
    apply Algebra.discr_not_zero_of_basis ℚ p.basis
    rw [← ha, h, map_zero]
  refine ⟨a.natAbs, ⟨Int.natAbs_pos.mpr ha0, fun z hz => ?_⟩, ?_⟩
  · have hm := Algebra.discr_mul_isIntegral_mem_adjoin ℚ (B := p) hp hz
    rw [← ha, algebraMap_smul, zsmul_eq_mul] at hm
    have hm' : (a.natAbs : K) * z ∈ Algebra.adjoin ℤ ({p.gen} : Set K) := by
      rw [← Int.cast_natCast, Int.natCast_natAbs]
      rcases abs_choice a with he | he
      · rwa [he]
      · rw [he, Int.cast_neg, neg_mul]
        exact neg_mem hm
    obtain ⟨Q, hQ, he⟩ := (PowerBasis.mem_span_pow p.dim_ne_zero).mp
      (mem_span_of_mem_scaled_adjoin p hp hg hm')
    refine ⟨Q, p.finrank.symm ▸ hQ, ?_⟩
    simpa [aeval_def] using he.symm
  · have hb := powerBasis_discr_le p (H := A.H) fun φ => by
      rw [hg]
      exact A.house φ.toRingHom
    change (a : ℚ) = Algebra.discr ℚ p.basis at ha
    rw [← ha, map_intCast, Complex.norm_intCast, ← Int.cast_abs,
      Int.abs_eq_natAbs, Int.cast_natCast] at hb
    unfold Data.denBound
    exact_mod_cast hb

end TorsionFields.Budget
