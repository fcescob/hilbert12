import Research.Geometry.OpenDiskEtaleFinite

/-! Pointed automorphisms commuting with the return map permute the evaluations
on each inverse level. Periodicity here fixes the evaluation, not just its kernel. -/
namespace TorsionFields.Geometry.OpenDisk

open IsLocalRing MvPowerSeries Rigidity.Chart Rigidity.InverseSpectrum PrimeSpectrum
open scoped Classical

section Centered

variable {O J : Type} [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [Fintype J]
  {g : R O J →ₐ[O] R O J}

lemma apply_eq_subst_of_centered (hg : ∀ i, constantCoeff (g (X i)) = 0) (u : R O J) :
    g u = u.subst (fun i => g (X i)) := by
  have hs := hasSubst_of_constantCoeff_zero hg
  have he : g = substAlgHom hs := by
    refine Disk.seriesHom_ext (fun i => ?_) fun i => (substAlgHom_X hs i).symm
    rw [mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_constantCoeff, hg]
    exact not_isUnit_zero
  exact (AlgHom.congr_fun he u).trans (substAlgHom_apply hs u)

lemma constantCoeff_of_centered (hg : ∀ i, constantCoeff (g (X i)) = 0) (u : R O J) :
    constantCoeff (g u) = constantCoeff u := by
  have hs := hasSubst_of_constantCoeff_zero hg
  have h := constantCoeff_subst_eq_zero hs hg (f := u - C (constantCoeff u)) (by simp)
  rwa [subst_sub hs, subst_C, ← apply_eq_subst_of_centered hg, map_sub, constantCoeff_C,
    sub_eq_zero] at h

lemma constantCoeff_pow_of_centered (hg : ∀ i, constantCoeff (g (X i)) = 0)
    (n : ℕ) (u : R O J) : constantCoeff ((g ^ n) u) = constantCoeff u := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', AlgHom.mul_apply, constantCoeff_of_centered hg, ih]

lemma jacobian_end_pow (hg : ∀ i, constantCoeff (g (X i)) = 0) (n : ℕ) :
    jacobian (fun i => (g ^ n) (X i)) = jacobian (fun i => g (X i)) ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact jacobian_X
  | succ n ih =>
    have hz (i : J) : constantCoeff ((g ^ n) (X i)) = 0 := by
      rw [constantCoeff_pow_of_centered hg, constantCoeff_X]
    rw [pow_succ', pow_succ]
    simp only [AlgHom.mul_apply, apply_eq_subst_of_centered hg ((g ^ n) (X _))]
    rw [jacobian_subst hz hg, ih]

lemma isUnit_jacobian_of_pow (hg : ∀ i, constantCoeff (g (X i)) = 0) {n : ℕ} (hn : 0 < n)
    (hu : IsUnit (jacobian (fun i => (g ^ n) (X i)))) :
    IsUnit (jacobian (fun i => g (X i))) := by
  rwa [jacobian_end_pow hg, isUnit_pow_iff hn.ne'] at hu

/-- The two-sided formal inverse gives a bijection on integral series. -/
theorem bijective_of_isUnit_jacobian (hg : ∀ i, constantCoeff (g (X i)) = 0)
    (hu : IsUnit (jacobian (fun i => g (X i)))) : Function.Bijective g := by
  obtain ⟨K, hK, _, hgK, hKg⟩ := exists_inverse hg hu
  have hs := hasSubst_of_constantCoeff_zero hg
  have ht := hasSubst_of_constantCoeff_zero hK
  have hl : Function.LeftInverse (subst K) g := by
    intro u
    rw [apply_eq_subst_of_centered hg, subst_comp_subst_apply hs ht, funext hgK, subst_self]
    rfl
  have hr : Function.RightInverse (subst K) g := by
    intro u
    rw [apply_eq_subst_of_centered hg, subst_comp_subst_apply ht hs, funext hKg, subst_self]
    rfl
  exact ⟨hl.injective, hr.surjective⟩

theorem injective_of_isUnit_jacobian (hg : ∀ i, constantCoeff (g (X i)) = 0)
    (hu : IsUnit (jacobian (fun i => g (X i)))) : Function.Injective g :=
  (bijective_of_isUnit_jacobian hg hu).1

end Centered

/-- A finite ring map has only finitely many lifts of a field-valued point.
Surjectivity of the operator cancels the initial segment of the orbit. -/
private lemma periodic_eval {A B F : Type} [CommRing A] [CommRing B] [Field F]
    (f : A →+* B) (hf : f.Finite) (e : B →+* F) (g : B →+* B) (hs : Function.Surjective g)
    (he : ∀ n : ℕ, ∀ a, e ((g ^ n) (f a)) = e (f a)) :
    ∃ n : ℕ, 0 < n ∧ ∀ u, e ((g ^ n) u) = e u := by
  let := f.toAlgebra
  let := (e.comp f).toAlgebra
  have : Module.Finite A B := hf
  let v (n : ℕ) : B →ₐ[A] F := ⟨e.comp (g ^ n), he n⟩
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite v
  obtain ⟨a, b, hab, hv⟩ : ∃ a b, a < b ∧ v a = v b := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨i, j, h, heq⟩
    · exact ⟨j, i, h, heq.symm⟩
  refine ⟨b - a, Nat.sub_pos_of_lt hab, fun u => ?_⟩
  have ha : Function.Surjective (g ^ a) := by rw [RingHom.coe_pow]; exact hs.iterate a
  obtain ⟨x, rfl⟩ := ha u
  change e (((g ^ (b - a)) * (g ^ a)) x) = e ((g ^ a) x)
  rw [← pow_add, Nat.sub_add_cancel hab.le]
  exact AlgHom.congr_fun hv.symm x

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [CharZero O] {J : Type} [Fintype J] (D : OpenDisk p O J)
  [IsAdicComplete (maximalIdeal O) O] {g : R O J →ₐ[O] R O J}

/-- Each inverse point is fixed pointwise by a positive power, with one power
working for all functions in the complete local ring. -/
theorem periodic_of_isUnit_jacobian (hg : ∀ i, constantCoeff (g (X i)) = 0)
    (hc : Commute g.toRingHom D.f) (hu : IsUnit (jacobian (fun i => g (X i))))
    {t : PrimeSpectrum (R O J)} (ht : t ∈ inverseOrbit D.f (origin O J)) :
    ∃ n : ℕ, 0 < n ∧ ∀ u, (g ^ n) u - u ∈ t.asIdeal := by
  obtain ⟨k, hk⟩ := ht
  let e := algebraMap (R O J) t.asIdeal.ResidueField
  have hz (u : R O J) : e ((D.f ^ k) u) = 0 ↔ constantCoeff u = 0 := by
    unfold e
    rw [Ideal.algebraMap_residueField_eq_zero]
    change u ∈ (comap (D.f ^ k) t).asIdeal ↔ _
    rw [comap_pow, hk]
    rfl
  have hfin (n : ℕ) : (D.f ^ n).Finite := by
    induction n with
    | zero => exact RingHom.Finite.id _
    | succ n ih => rw [pow_succ, RingHom.mul_def]; exact ih.comp D.f_finite
  have hp (n : ℕ) (u : R O J) : (g.toRingHom ^ n) u = (g ^ n) u := by
    rw [RingHom.coe_pow, AlgHom.coe_pow]
    rfl
  have he (n : ℕ) (a : R O J) : e ((g.toRingHom ^ n) ((D.f ^ k) a)) = e ((D.f ^ k) a) := by
    have heq : (g.toRingHom ^ n) ((D.f ^ k) a) = (D.f ^ k) ((g.toRingHom ^ n) a) :=
      RingHom.congr_fun (hc.pow_pow n k).eq a
    rw [heq, ← sub_eq_zero, ← map_sub, ← map_sub, hz, map_sub, sub_eq_zero, hp]
    exact constantCoeff_pow_of_centered hg n a
  obtain ⟨n, hn, h⟩ := periodic_eval _ (hfin k) e g.toRingHom (bijective_of_isUnit_jacobian hg hu).2 he
  refine ⟨n, hn, fun u => Ideal.algebraMap_residueField_eq_zero.mp ?_⟩
  rw [map_sub, sub_eq_zero, ← hp]
  exact h u

#print axioms jacobian_end_pow
#print axioms isUnit_jacobian_of_pow
#print axioms bijective_of_isUnit_jacobian
#print axioms injective_of_isUnit_jacobian
#print axioms periodic_of_isUnit_jacobian

end TorsionFields.Geometry.OpenDisk
