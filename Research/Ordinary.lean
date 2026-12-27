import Research.Lang
import Research.OrdinaryInverse

/-! Integral coordinates for an ordinary Frobenius lift. A Lang basis normalizes
the linear part; semilinearity preserves the absolute Frobenius on the special
fiber. The normalized chart then pulls back along the same basis. -/

namespace TorsionFields.Rigidity.Chart

open IsLocalRing MvPowerSeries

noncomputable section

variable {ι R : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
  {p : ℕ} {σ : R →+* R} {F : ι → MvPowerSeries ι R} {B : Matrix ι ι R}

private theorem subst_linear_cancel (hB : IsUnit B) (f : MvPowerSeries ι R) :
    (f.subst (linearSubst B)).subst (linearSubst B⁻¹) = f ∧
    (f.subst (linearSubst B⁻¹)).subst (linearSubst B) = f := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp hB
  simp only [subst_comp_subst_apply (hasSubst_linearSubst _) (hasSubst_linearSubst _),
    linearSubst_mul, B.mul_nonsing_inv hu, B.nonsing_inv_mul hu, linearSubst_one,
    subst_self, id_eq, and_self]

/-- The target basis is twisted, the source basis is not. -/
private def normalize (σ : R →+* R) (F : ι → MvPowerSeries ι R) (B : Matrix ι ι R) :=
  fun i => (((linearSubst B i).map σ).subst F).subst (linearSubst B⁻¹)

private theorem pullback_iff (hF : HasSubst F) (hB : IsUnit B)
    (hg : HasSubst (normalize σ F B)) (f : MvPowerSeries ι R) :
    ((f.subst (linearSubst B)).map σ).subst F = (1 + f.subst (linearSubst B)) ^ p - 1 ↔
    (f.map σ).subst (normalize σ F B) = (1 + f) ^ p - 1 := by
  have hb := hasSubst_linearSubst B
  have eq (i : ι) : (normalize σ F B i).subst (linearSubst B) = ((linearSubst B i).map σ).subst F :=
    (subst_linear_cancel hB _).2
  have mul : (1 + f.subst (linearSubst B)) ^ p - 1 = ((1 + f) ^ p - 1).subst (linearSubst B) := by
    rw [← substAlgHom_apply hb, ← substAlgHom_apply hb, map_sub, map_pow, map_add, map_one]
  rw [map_subst hb, subst_comp_subst_apply (hb.map σ) hF, ← funext eq,
    ← subst_comp_subst_apply hg hb, mul]
  constructor
  · intro h
    rw [← (subst_linear_cancel hB ((f.map σ).subst (normalize σ F B))).1,
      h, (subst_linear_cancel hB _).1]
  · exact fun h => congrArg (subst (linearSubst B)) h

variable [IsLocalRing R] [hprime : Fact p.Prime]

omit [Fintype ι] [DecidableEq ι] hprime in
/-- Equality in the special fiber is coefficientwise congruence modulo `p`. -/
theorem residue_eq_iff (hp : maximalIdeal R = Ideal.span {(p : R)})
    (f g : MvPowerSeries ι R) :
    f.map (residue R) = g.map (residue R) ↔ ∀ d, (p : R) ∣ coeff d (f - g) := by
  simp only [MvPowerSeries.ext_iff, coeff_map, ← Ideal.mem_span_singleton, ← hp,
    ← residue_eq_zero_iff, map_sub, sub_eq_zero]

private theorem normalize_lift (hp : maximalIdeal R = Ideal.span {(p : R)})
    (hσ : ∀ a, residue R (σ a) = residue R a ^ p)
    (hF : ∀ i, constantCoeff (F i) = 0) (hred : ∀ i, (F i).map (residue R) = X i ^ p)
    {A : Matrix ι ι R} (hJ : jacobian F = p • A) (hB : IsUnit B) (hlang : B.map σ * A = B) :
    Lift p σ (normalize σ F B) := by
  have : CharP (ResidueField R) p := by
    rw [CharP.charP_iff_prime_eq_zero hprime.out, ← map_natCast (residue R),
      residue_eq_zero_iff, hp]
    exact Ideal.mem_span_singleton_self _
  have hf := hasSubst_of_constantCoeff_zero hF
  have hu := hasSubst_linearSubst B⁻¹
  have hz (i : ι) : constantCoeff ((linearSubst B i).map σ) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      constantCoeff_linearSubst, map_zero]
  have ht (i : ι) : constantCoeff (((linearSubst B i).map σ).subst F) = 0 :=
    constantCoeff_subst_eq_zero hf hF (hz i)
  have hg (i : ι) : constantCoeff (normalize σ F B i) = 0 :=
    constantCoeff_subst_eq_zero hu (constantCoeff_linearSubst _) (ht i)
  have hinv := B.mul_nonsing_inv ((Matrix.isUnit_iff_isUnit_det _).mp hB)
  refine ⟨(tangent_iff_jacobian hg).mpr ?_, ?_, ?_⟩
  · unfold normalize
    rw [jacobian_subst ht (constantCoeff_linearSubst _), jacobian_subst hz hF,
      jacobian_map, jacobian_linearSubst, jacobian_linearSubst, hJ, Matrix.mul_smul, hlang,
      Matrix.smul_mul, hinv]
  · intro a
    rw [← Ideal.mem_span_singleton, ← hp, ← residue_eq_zero_iff, map_sub, hσ, map_pow, sub_self]
  · intro i
    have h := map_defect_eq_zero (residue R) hσ hf hred (linearSubst B i)
    rw [defect, map_sub, sub_eq_zero, map_sub, map_pow, map_add, map_one,
      ← map_frobenius_expand p hprime.out.ne_zero, map_add, map_one, map_add, map_one,
      add_sub_cancel_left, map_frobenius_expand p hprime.out.ne_zero] at h
    rw [← residue_eq_iff hp, normalize, map_subst hu, h, ← map_pow, ← map_subst hu,
      subst_pow hu, linearSubst_mul, hinv, linearSubst_one, map_pow, map_X]

variable [IsAdicComplete (maximalIdeal R) R]

/-- A prescribed Lang basis determines a unique integral chart. This only uses
regularity of `p`, and does not require the coefficient endomorphism to be invertible. -/
theorem existsUnique_chart_of_lang (hp : maximalIdeal R = Ideal.span {(p : R)})
    (reg : IsLeftRegular (p : R)) (hσ : ∀ a, residue R (σ a) = residue R a ^ p)
    (hF : ∀ i, constantCoeff (F i) = 0) (hred : ∀ i, (F i).map (residue R) = X i ^ p)
    {A : Matrix ι ι R} (hJ : jacobian F = p • A) (hB : IsUnit B) (hlang : B.map σ * A = B) :
    ∃! H : ι → MvPowerSeries ι R, (∀ i, constantCoeff (H i) = 0) ∧ jacobian H = B ∧
      ∀ i, ((H i).map σ).subst F = (1 + H i) ^ p - 1 := by
  have : IsAdicComplete (Ideal.span {(p : R)}) R := hp ▸ inferInstanceAs
    (IsAdicComplete (maximalIdeal R) R)
  have L := normalize_lift hp hσ hF hred hJ hB hlang
  choose U hU hlin he using fun i => (L.existsUnique_chart reg i).exists
  have hj : jacobian U = 1 := by
    simpa only [one_smul] using (tangent_iff_jacobian (p := 1) hU).mp
      ⟨hU, fun i => by rw [hlin, Nat.cast_one, one_smul]⟩
  have hf := hasSubst_of_constantCoeff_zero hF
  have hg := hasSubst_of_constantCoeff_zero L.constant
  refine ⟨fun i => (U i).subst (linearSubst B), ⟨fun i => ?_, ?_, fun i => ?_⟩, ?_⟩
  · exact constantCoeff_subst_eq_zero (hasSubst_linearSubst _) (constantCoeff_linearSubst _) (hU i)
  · rw [jacobian_subst hU (constantCoeff_linearSubst _), hj, jacobian_linearSubst, one_mul]
  · exact (pullback_iff hf hB hg _).mpr (he i)
  · rintro H ⟨hz, hJH, heH⟩
    let V := fun i => (H i).subst (linearSubst B⁻¹)
    have hv (i : ι) : constantCoeff (V i) = 0 :=
      constantCoeff_subst_eq_zero (hasSubst_linearSubst _) (constantCoeff_linearSubst _) (hz i)
    have htv : Tangent 1 V := by
      rw [tangent_iff_jacobian hv, one_smul]
      unfold V
      rw [jacobian_subst hz (constantCoeff_linearSubst _), hJH, jacobian_linearSubst,
        B.mul_nonsing_inv ((Matrix.isUnit_iff_isUnit_det _).mp hB)]
    funext i
    have hvu : V i = U i := by
      apply (L.existsUnique_chart reg i).unique _ ⟨hU i, hlin i, he i⟩
      refine ⟨hv i, by simpa only [Nat.cast_one, one_smul] using htv.linear i,
        (pullback_iff hf hB hg _).mp ?_⟩
      dsimp only [V]
      rw [(subst_linear_cancel hB _).2, heH]
    rw [← hvu]
    exact (subst_linear_cancel hB (H i)).2.symm

/-- Ordinary formal coordinates over an unramified complete local domain. The chart and
its inverse have coefficients in `R`, the tangent matrix is a Lang basis, and both
composition identities and the Frobenius conjugacy are identities of formal series. -/
theorem exists_ordinary_chart [IsDomain R] [CharZero R]
    [Algebra (ZMod p) (ResidueField R)] [IsAlgClosure (ZMod p) (ResidueField R)]
    (hp : maximalIdeal R = Ideal.span {(p : R)}) (σ : R ≃+* R)
    (hσ : ∀ a, residue R (σ a) = residue R a ^ p)
    (hF : ∀ i, constantCoeff (F i) = 0) (hred : ∀ i, (F i).map (residue R) = X i ^ p)
    {A : Matrix ι ι R} (hJ : jacobian F = p • A) (hA : IsUnit A) :
    ∃ H K : ι → MvPowerSeries ι R, (∀ i, constantCoeff (H i) = 0) ∧
      IsUnit (jacobian H) ∧ (jacobian H).map σ * A = jacobian H ∧
      (∀ i, ((H i).map σ.toRingHom).subst F = (1 + H i) ^ p - 1) ∧
      (∀ i, constantCoeff (K i) = 0) ∧ jacobian K = (jacobian H)⁻¹ ∧
      (∀ i, (H i).subst K = X i) ∧ (∀ i, (K i).subst H = X i) := by
  obtain ⟨B, hB, he⟩ := exists_lang_matrix hp σ hσ A hA
  have reg : IsLeftRegular (p : R) := fun _ _ h =>
    mul_left_cancel₀ (Nat.cast_ne_zero.mpr hprime.out.ne_zero) h
  obtain ⟨H, hH, hj, hf⟩ :=
    (existsUnique_chart_of_lang (σ := σ.toRingHom) hp reg hσ hF hred hJ hB he).exists
  subst B
  obtain ⟨K, hK⟩ := exists_inverse hH hB
  exact ⟨H, K, hH, hB, he, hf, hK⟩

end

end TorsionFields.Rigidity.Chart
