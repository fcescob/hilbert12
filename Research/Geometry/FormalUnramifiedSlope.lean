import Research.Geometry.FormalDividedDet
import Research.Geometry.FormalUnramified
import Research.OrdinaryInverse

/-! Slope one of the Jacobian of a formal Frobenius lift unramified off `p`. -/
namespace TorsionFields.Geometry.FormalUnramified
open MvPowerSeries Rigidity.Chart

variable {ι : Type*} {p : ℕ} [hp : Fact p.Prime]
local notation "S" => MvPowerSeries ι ℤ_[p]

private theorem isUnit_of_dvd_pow_of_reduction_ne_zero {b : S} {n : ℕ}
    (hb : b ∣ (p : S) ^ n) (hr : b.map PadicInt.toZMod ≠ 0) : IsUnit b := by
  have hk : RingHom.ker (map (σ := ι) (PadicInt.toZMod (p := p))) = Ideal.span {(p : S)} := by
    rw [ker_map_of_fg _ (Ideal.fg_of_isNoetherianRing _), PadicInt.ker_toZMod,
      PadicInt.maximalIdeal_eq_span_p, Ideal.map_span, Set.image_singleton, map_natCast]
  have hprime : Prime (p : S) := by
    have hne : (p : S) ≠ 0 := by
      intro h
      have he := congrArg constantCoeff h
      rw [map_natCast, map_zero] at he
      exact PadicInt.prime_p.ne_zero he
    have := NoZeroDivisors.to_isDomain (MvPowerSeries ι (ZMod p))
    apply (Ideal.span_singleton_prime hne).mp
    rw [← hk]
    exact RingHom.ker_isPrime _
  have hnot : ¬ (p : S) ∣ b := by
    rw [← Ideal.mem_span_singleton, ← hk, RingHom.mem_ker]
    exact hr
  obtain ⟨x, hx⟩ := hb
  obtain ⟨y, rfl⟩ := hprime.pow_dvd_of_dvd_mul_left n hnot (dvd_of_eq hx)
  refine isUnit_of_dvd_one ⟨y, mul_left_cancel₀ (pow_ne_zero n hprime.ne_zero) ?_⟩
  rw [mul_one, mul_left_comm, ← hx]

variable [Fintype ι] [DecidableEq ι]

/-- The nonvanishing mod `p` of the divided determinant rules out every
remaining factor, since the full determinant divides a power of `p`. -/
theorem full_jacobian_eq_p_smul (f : S →ₐ[ℤ_[p]] S)
    (hF : ∀ i, (f (X i)).map PadicInt.toZMod = X i ^ p)
    (hu : ∀ (J : Ideal S) [J.IsPrime], (p : S) ∉ J →
      (Localization.localRingHom (J.comap f.toRingHom) J f.toRingHom rfl).FormallyUnramified) :
    ∃ A : (Matrix ι ι S)ˣ, (Matrix.of fun i j ↦ pderiv j (f (X i))) =
      (p : S) • (A : Matrix ι ι S) := by
  obtain ⟨A, hA, hr⟩ := FormalDividedDet.exists_divided_jacobian (F := fun i ↦ f (X i)) hF
  obtain ⟨n, hd⟩ := det_dvd_pow_of_formallyUnramified f (p : S) hu
  rw [hA, Matrix.det_smul] at hd
  have ha := (Matrix.isUnit_iff_isUnit_det A).mpr
    (isUnit_of_dvd_pow_of_reduction_ne_zero (dvd_of_mul_left_dvd hd) hr)
  exact ⟨ha.unit, hA⟩

/-- At the origin, the matrix of linear coefficients is `p` times an integral
invertible matrix. No diagonalizability hypothesis is involved. -/
theorem jacobian_eq_p_smul (f : S →ₐ[ℤ_[p]] S)
    (hF : ∀ i, (f (X i)).map PadicInt.toZMod = X i ^ p)
    (hu : ∀ (J : Ideal S) [J.IsPrime], (p : S) ∉ J →
      (Localization.localRingHom (J.comap f.toRingHom) J f.toRingHom rfl).FormallyUnramified) :
    ∃ A : (Matrix ι ι ℤ_[p])ˣ, jacobian (fun i ↦ f (X i)) =
      (p : ℤ_[p]) • (A : Matrix ι ι ℤ_[p]) := by
  obtain ⟨A, hA⟩ := full_jacobian_eq_p_smul f hF hu
  have ha := A.isUnit.map (constantCoeff (σ := ι) (R := ℤ_[p])).mapMatrix
  refine ⟨ha.unit, ?_⟩
  rw [ha.unit_spec, RingHom.mapMatrix_apply]
  ext i j
  have h := congrArg constantCoeff (congrArg (fun M ↦ M i j) hA)
  change constantCoeff (pderiv j (f (X i))) = constantCoeff ((p : S) * A.val i j) at h
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_pderiv, zero_add, Finsupp.zero_apply,
    Nat.cast_zero, zero_add, mul_one, map_mul, map_natCast] at h
  exact h

/-- Substitution version for a tuple fixing the origin. -/
theorem jacobian_subst_eq_p_smul {F : ι → S} (h0 : ∀ i, constantCoeff (F i) = 0)
    (hF : ∀ i, (F i).map PadicInt.toZMod = X i ^ p)
    (hu : ∀ (J : Ideal S) [J.IsPrime], (p : S) ∉ J →
      let f := (substAlgHom (R := ℤ_[p]) (hasSubst_of_constantCoeff_zero h0)).toRingHom
      (Localization.localRingHom (J.comap f) J f rfl).FormallyUnramified) :
    ∃ A : (Matrix ι ι ℤ_[p])ˣ, jacobian F = (p : ℤ_[p]) • (A : Matrix ι ι ℤ_[p]) := by
  let f := substAlgHom (R := ℤ_[p]) (hasSubst_of_constantCoeff_zero h0)
  have he (i) : f (X i) = F i := substAlgHom_X _ i
  simpa only [he] using jacobian_eq_p_smul f (by simpa only [he] using hF) hu

#print axioms full_jacobian_eq_p_smul
#print axioms jacobian_eq_p_smul
#print axioms jacobian_subst_eq_p_smul
end TorsionFields.Geometry.FormalUnramified
