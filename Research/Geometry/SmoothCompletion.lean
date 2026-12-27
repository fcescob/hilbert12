import Research.Geometry.SmoothCompletionLift
import Research.Geometry.SmoothCompletionSeries
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.Smooth.AdicCompletion

/-! Formal coordinates at a rational point of an étale chart. The complete base may
itself have positive dimension; the variables vanish only in the residue field. -/
namespace TorsionFields.Geometry.Disk
open IsLocalRing MvPowerSeries

section Uniqueness
variable {O P A B : Type*} [CommRing O] [CommRing P] [CommRing A] [CommRing B]
  [Algebra O P] [Algebra P A] [Algebra O A] [IsScalarTower O P A]
  [Algebra P B] [Algebra O B] [IsScalarTower O P B]
  [IsLocalRing A] [IsLocalRing B] [IsHausdorff (maximalIdeal B) B]

/-- At a rational closed point, two local maps over the chart agree on the residue
field. Formal unramifiedness propagates this agreement to every infinitesimal order. -/
theorem formallyUnramified_local_ext [Algebra.FormallyUnramified P A]
    (hr : Function.Surjective (algebraMap O (ResidueField A)))
    (f g : A →ₐ[P] B) (hf : ∀ a ∈ maximalIdeal A, f a ∈ maximalIdeal B)
    (hg : ∀ a ∈ maximalIdeal A, g a ∈ maximalIdeal B) : f = g := by
  have hsep : ⨅ n : ℕ, maximalIdeal B ^ n = ⊥ := by
    simpa only [smul_eq_mul, Ideal.mul_top] using
      (inferInstance : IsHausdorff (maximalIdeal B) B).iInf_pow_smul
  apply Algebra.FormallyUnramified.ext_of_iInf _ hsep
  intro a
  obtain ⟨c, hc⟩ := hr (residue A a)
  have ha : a - algebraMap O A c ∈ maximalIdeal A := by
    rw [← residue_eq_zero_iff, map_sub, sub_eq_zero]
    exact hc.symm
  have h (u : A →ₐ[P] B) (hu : ∀ a ∈ maximalIdeal A, u a ∈ maximalIdeal B) :
      Ideal.Quotient.mk (maximalIdeal B) (u a) = Ideal.Quotient.mk _ (algebraMap O B c) := by
    rw [Ideal.Quotient.eq, ← (u.restrictScalars O).commutes c,
      AlgHom.restrictScalars_apply, ← map_sub]
    exact hu _ ha
  exact (h f hf).trans (h g hg).symm
end Uniqueness

variable {ι O A : Type*} [Finite ι] [CommRing O]

/-- A power series endomorphism fixing the polynomials fixes all coefficients. -/
theorem series_end_eq_id (f : MvPowerSeries ι O →ₐ[MvPolynomial ι O] MvPowerSeries ι O) :
    f = AlgHom.id _ _ := by
  let e := toAdicCompletionAlgEquiv ι O
  let g := e.toAlgHom.comp (f.comp e.symm.toAlgHom)
  apply AlgHom.ext
  intro x
  apply e.injective
  have h := completion_end_eq_id _ (MvPolynomial.idealOfVars_fg ι O) g.toRingHom g.commutes (e x)
  change e (f (e.symm (e x))) = e x at h
  rwa [e.symm_apply_apply] at h

variable [CommRing A] [IsLocalRing A] [Algebra (MvPolynomial ι O) A]

private theorem exists_series_to_completion [IsNoetherianRing A]
    (hx : ∀ i, algebraMap (MvPolynomial ι O) A (MvPolynomial.X i) ∈ maximalIdeal A) :
    Nonempty (MvPowerSeries ι O →ₐ[MvPolynomial ι O] AdicCompletion (maximalIdeal A) A) := by
  let B := AdicCompletion (maximalIdeal A) A
  let j := algebraMap A B
  let t := Algebra.ofId (MvPolynomial ι O) B
  have ht : (MvPolynomial.idealOfVars ι O).map t ≤ maximalIdeal B := by
    apply Ideal.map_le_iff_le_comap.mpr
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact map_maximalIdeal_le j (Ideal.mem_map_of_mem j (hx i))
  obtain ⟨g, _⟩ := exists_completionLift _ _ t ht
  exact ⟨g.comp (toAdicCompletionAlgEquiv ι O).toAlgHom⟩

variable [IsLocalRing O] [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O]
  [Algebra O A] [IsScalarTower O (MvPolynomial ι O) A] [IsLocalHom (algebraMap O A)]

/-- Lift the closed point to a power series expansion, before completing the source. -/
theorem exists_formallySmooth_seriesLift [Algebra.FormallySmooth (MvPolynomial ι O) A]
    (hr : Function.Surjective (algebraMap O (ResidueField A)))
    (hx : ∀ i, algebraMap (MvPolynomial ι O) A (MvPolynomial.X i) ∈ maximalIdeal A) :
    ∃ f : A →ₐ[MvPolynomial ι O] MvPowerSeries ι O,
      (maximalIdeal A).map f ≤ maximalIdeal (MvPowerSeries ι O) := by
  let S := MvPowerSeries ι O
  have hs : IsLocalHom (algebraMap O S) := by
    constructor
    intro a ha
    exact (constantCoeff_C a) ▸ (isUnit_iff_constantCoeff.mp
      (show IsUnit (C a : MvPowerSeries ι O) from ha))
  have hb : Function.Bijective (ResidueField.map (algebraMap O A)) := by
    refine ⟨RingHom.injective _, fun a => ?_⟩
    obtain ⟨c, rfl⟩ := hr a
    exact ⟨residue O c, ResidueField.map_residue _ _⟩
  let e := RingEquiv.ofBijective _ hb
  let u := (ResidueField.map (algebraMap O S)).comp e.symm.toRingHom
  let r := u.comp (residue A)
  have he (c : O) : e.symm (residue A (algebraMap O A c)) = residue O c := by
    rw [RingEquiv.symm_apply_eq]
    exact (ResidueField.map_residue _ _).symm
  have hρ : r.comp (algebraMap (MvPolynomial ι O) A) =
      (residue S).comp (algebraMap (MvPolynomial ι O) S) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change r (algebraMap (MvPolynomial ι O) A (MvPolynomial.C c)) =
        residue S (algebraMap (MvPolynomial ι O) S (MvPolynomial.C c))
      rw [MvPolynomial.C_eq_algebraMap,
        ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
      change ResidueField.map (algebraMap O S) (e.symm (residue A (algebraMap O A c))) = _
      rw [he, ResidueField.map_residue]
    · intro i
      change u (residue A (algebraMap (MvPolynomial ι O) A (MvPolynomial.X i))) =
        residue S (algebraMap (MvPolynomial ι O) S (MvPolynomial.X i))
      rw [(residue_eq_zero_iff _).mpr (hx i), map_zero, eq_comm, residue_eq_zero_iff,
        show algebraMap (MvPolynomial ι O) S (MvPolynomial.X i) = X i from MvPolynomial.coe_X i,
        series_maximalIdeal_eq]
      exact Submodule.mem_sup_right (Ideal.subset_span (Set.mem_range_self i))
  let ρ : A →ₐ[MvPolynomial ι O] S ⧸ maximalIdeal S := ⟨r, fun p => DFunLike.congr_fun hρ p⟩
  have := series_isAdicComplete (ι := ι) (O := O)
  obtain ⟨g, hg⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete ρ
  refine ⟨g, Ideal.map_le_iff_le_comap.mpr fun a ha => ?_⟩
  rw [Ideal.mem_comap]
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change ((Ideal.Quotient.mkₐ _ (maximalIdeal S)).comp g) a = 0
  rw [hg]
  change u (residue A a) = 0
  rw [(residue_eq_zero_iff _).mpr ha, map_zero]

variable [IsNoetherianRing A] [Algebra.FormallyEtale (MvPolynomial ι O) A]

/-- The formal inverse function theorem for a pointed formally étale polynomial chart.
The equivalence is over the polynomial ring, so it remembers all chosen coordinates. -/
theorem nonempty_smoothCompletionEquiv
    (hr : Function.Surjective (algebraMap O (ResidueField A)))
    (hx : ∀ i, algebraMap (MvPolynomial ι O) A (MvPolynomial.X i) ∈ maximalIdeal A) :
    Nonempty (AdicCompletion (maximalIdeal A) A ≃ₐ[MvPolynomial ι O] MvPowerSeries ι O) := by
  let B := AdicCompletion (maximalIdeal A) A
  let P := MvPolynomial ι O
  have := series_isAdicComplete (ι := ι) (O := O)
  obtain ⟨f, hf⟩ := exists_formallySmooth_seriesLift hr hx
  obtain ⟨F, hF⟩ := exists_completionLift _ _ f hf
  obtain ⟨G⟩ := exists_series_to_completion hx
  have hFG := series_end_eq_id (F.comp G)
  have hG : IsLocalHom G.toRingHom := by
    constructor
    intro s hs
    have h : F (G s) = s := DFunLike.congr_fun hFG s
    exact h ▸ (show IsUnit (F (G s)) from hs.map F)
  let j := IsScalarTower.toAlgHom P A B
  have he : G.comp f = j := by
    apply formallyUnramified_local_ext hr
    · intro a ha
      exact map_maximalIdeal_le G.toRingHom
        (Ideal.mem_map_of_mem _ (hf (Ideal.mem_map_of_mem _ ha)))
    · intro a ha
      exact map_maximalIdeal_le (algebraMap A B) (Ideal.mem_map_of_mem _ ha)
  refine ⟨AlgEquiv.ofAlgHom F G hFG (AlgHom.ext fun x => ?_)⟩
  apply completion_end_eq_id _ (maximalIdeal A).fg_of_isNoetherianRing (G.comp F).toRingHom _ x
  intro a
  change G (F (algebraMap A B a)) = _
  rw [hF]
  exact DFunLike.congr_fun he a

/-- Formal coordinates over a complete noetherian local base, in particular a field. -/
noncomputable def smoothCompletionEquiv
    (hr : Function.Surjective (algebraMap O (ResidueField A)))
    (hx : ∀ i, algebraMap (MvPolynomial ι O) A (MvPolynomial.X i) ∈ maximalIdeal A) :
    AdicCompletion (maximalIdeal A) A ≃ₐ[O] MvPowerSeries ι O :=
  (Classical.choice (nonempty_smoothCompletionEquiv hr hx)).restrictScalars O

@[simp] theorem smoothCompletionEquiv_X
    (hr : Function.Surjective (algebraMap O (ResidueField A)))
    (hx : ∀ i, algebraMap (MvPolynomial ι O) A (MvPolynomial.X i) ∈ maximalIdeal A) (i : ι) :
    smoothCompletionEquiv hr hx (algebraMap A _ (algebraMap (MvPolynomial ι O) A
      (MvPolynomial.X i))) = X i := by
  rw [smoothCompletionEquiv, AlgEquiv.restrictScalars_apply,
    ← IsScalarTower.algebraMap_apply, AlgEquiv.commutes]
  exact MvPolynomial.coe_X i

/-- In particular, completion at a smooth rational point of a generic fiber is a domain. -/
theorem isDomain_completion_of_formallyEtale [IsDomain O]
    (hr : Function.Surjective (algebraMap O (ResidueField A)))
    (hx : ∀ i, algebraMap (MvPolynomial ι O) A (MvPolynomial.X i) ∈ maximalIdeal A) :
    IsDomain (AdicCompletion (maximalIdeal A) A) := by
  have := NoZeroDivisors.to_isDomain (MvPowerSeries ι O)
  exact (smoothCompletionEquiv hr hx).injective.isDomain (smoothCompletionEquiv hr hx)

#print axioms smoothCompletionEquiv
#print axioms smoothCompletionEquiv_X
#print axioms isDomain_completion_of_formallyEtale
end TorsionFields.Geometry.Disk
