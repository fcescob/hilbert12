import Research.InverseSpectrum
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.LocalizationLocalization

/-! Passage of source-point étaleness through a pushout, and of a power
congruence from an adically dense subring. -/
namespace TorsionFields.Geometry.Disk
open IsLocalRing PrimeSpectrum

/-- Localize the original source at the contracted prime, then base change.
The new local ring is a further localization of that pushout. -/
theorem isEtaleAt_pushout {A B C D : Type*}
    [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    [Algebra A B] [Algebra A C] [Algebra B D] [Algebra C D] [Algebra A D]
    [IsScalarTower A B D] [IsScalarTower A C D] [h : Algebra.IsPushout A C B D]
    (P : PrimeSpectrum D)
    (he : Algebra.IsEtaleAt A (comap (algebraMap B D) P).asIdeal) :
    Algebra.IsEtaleAt C P.asIdeal := by
  let M := (comap (algebraMap B D) P).asIdeal.primeCompl
  let N := Algebra.algebraMapSubmonoid D M
  let E := Localization N
  have : Algebra.FormallyEtale A (Localization M) := he
  have : Algebra.IsPushout A B C D := h.symm
  have : IsScalarTower A (Localization M) E := .to₁₃₄ A B _ _
  have : IsScalarTower A C E := .to₁₂₄ A C D E
  have : Algebra.IsPushout A C (Localization M) E := by
    rw [Algebra.IsPushout.comm, Algebra.IsPushout.comp_iff A B C D, Algebra.IsPushout.comm]
    exact Algebra.isPushout_of_isLocalization M _ _ _
  have : Algebra.FormallyEtale C E :=
    .of_equiv (Algebra.IsPushout.equiv A C (Localization M) E)
  have hN : N ≤ P.asIdeal.primeCompl := by
    rintro _ ⟨x, hx, rfl⟩
    exact hx
  let L := Localization.AtPrime P.asIdeal
  let : Algebra E L := IsLocalization.localizationAlgebraOfSubmonoidLe E L _ _ hN
  have : IsScalarTower D E L := IsLocalization.localization_isScalarTower_of_submonoid_le E L _ _ hN
  have : IsScalarTower C E L := .to₁₃₄ C D E L
  have : Algebra.FormallyEtale E L := .localization_base N
  exact Algebra.FormallyEtale.comp C E L

/-- Arbitrary disk functions admit representatives in the local ring at every
finite precision. -/
theorem exists_approx {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (n : ℕ) (x : AdicCompletion (maximalIdeal R) R) :
    ∃ y : R, x - algebraMap R (AdicCompletion (maximalIdeal R) R) y ∈
      maximalIdeal (AdicCompletion (maximalIdeal R) R) ^ n := by
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
  refine ⟨y, ?_⟩
  rw [AdicCompletion.maximalIdeal_eq_map, ← Ideal.map_pow, ← Submodule.restrictScalars_mem R,
    ← Ideal.smul_top_eq_map, AdicCompletion.pow_smul_top_eq_ker_eval
      (maximalIdeal R).fg_of_isNoetherianRing, LinearMap.mem_ker, map_sub, sub_eq_zero]
  exact hy.symm

/-- A power congruence modulo any ideal can be tested on a dense subring:
locality controls the approximation error, and the quotient is separated. -/
theorem frobenius_of_dense {R S : Type*} [CommRing R] [CommRing S]
    [IsNoetherianRing S] [IsLocalRing S] (j : R →+* S) (g : S →+* S) [IsLocalHom g]
    {I : Ideal S} {Q : ℕ} (hd : ∀ (n : ℕ) (x : S), ∃ y, x - j y ∈ maximalIdeal S ^ n)
    (hF : ∀ y, g (j y) - (j y) ^ Q ∈ I) (x : S) : g x - x ^ Q ∈ I := by
  rw [← Ideal.Quotient.eq, IsHausdorff.eq_iff_smodEq (I := maximalIdeal S)]
  intro n
  obtain ⟨y, hy⟩ := hd n x
  have hg : g x - g (j y) ∈ maximalIdeal S ^ n := by
    have h := Ideal.mem_map_of_mem g hy
    rw [map_sub, Ideal.map_pow] at h
    exact Ideal.pow_right_mono (map_maximalIdeal_le g) n h
  have hp : x ^ Q - (j y) ^ Q ∈ maximalIdeal S ^ n := by
    rw [← Ideal.Quotient.eq, map_pow, map_pow, Ideal.Quotient.eq.mpr hy]
  have h := Ideal.mem_map_of_mem (Ideal.Quotient.mk I) ((maximalIdeal S ^ n).sub_mem hg hp)
  rw [sub_sub_sub_comm, map_sub, Ideal.Quotient.eq_zero_iff_mem.mpr (hF y), sub_zero,
    map_sub] at h
  rw [SModEq.sub_mem, Ideal.smul_top_eq_map, Submodule.restrictScalars_mem,
    Ideal.Quotient.algebraMap_eq]
  exact h

#print axioms isEtaleAt_pushout
#print axioms frobenius_of_dense
end TorsionFields.Geometry.Disk
