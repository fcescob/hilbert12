import Research.Combined.CMBase

noncomputable section
namespace TorsionFields.Combined
open Hilbert12 Hilbert12.CM Hilbert12.CM.RationalEvaluation
open scoped NumberField WeierstrassCurve

/-- Integer division points away from the pole have algebraic coordinates on
any period model whose two invariants are algebraic. -/
lemma algebraic_torsion {L : PeriodPair} (h₂ : IsAlgebraic ℚ L.g₂)
    (h₃ : IsAlgebraic ℚ L.g₃) (z : ℂ) (n : ℕ) (hn : 0 < n)
    (hnz : (n : ℂ) * z ∈ L.lattice) (hz : z ∉ L.lattice) :
    IsAlgebraic ℚ (L.weierstrassP z) := by
  let A := algebraicClosure ℚ ℂ
  let g₂ : A := ⟨L.g₂, mem_algebraicClosure_iff.mpr h₂⟩
  let g₃ : A := ⟨L.g₃, mem_algebraicClosure_iff.mpr h₃⟩
  let W : WeierstrassCurve.Affine A := ⟨0, 0, 0, -g₂ / 4, -g₃ / 4⟩
  have hW : (W⁄ℂ) = periodPairShortCurve L := by
    ext <;> simp [W, periodPairShortCurve, map_ofNat] <;> rfl
  let f := (periodPairTorusHom L (periodPairPoint_add L)).comp
    (QuotientAddGroup.mk' L.lattice.toAddSubgroup)
  have hf : ∀ t, f t = 0 ↔ t ∈ L.lattice := periodPairPoint_eq_zero_iff L
  have hs : Function.Surjective f :=
    (periodPairTorusMap_surjective L).comp (QuotientAddGroup.mk'_surjective L.lattice.toAddSubgroup)
  have ht := finite_integerDivisionPoints_of_uniformization f hf hs hn.ne'
  have hp : ∃ hxy : (periodPairShortCurve L).Nonsingular
      (L.weierstrassP z) (L.derivWeierstrassP z / 2),
      n • WeierstrassCurve.Affine.Point.some _ _ hxy = 0 := by
    have h : n • periodPairPoint L z = 0 := (nsmul_point_eq_zero_iff f hf z n).mpr hnz
    rw [periodPairPoint_of_not_mem L hz] at h
    unfold WeierstrassCurve.Affine.Point.mk at h
    exact ⟨_, h⟩
  rw [← hW] at ht hp
  obtain ⟨hxy, hP⟩ := hp
  exact (isAlgebraic_affine_division_coordinates W n ht hxy hP).1.restrictScalars ℚ

/-- The kernel of a lattice inclusion consists of integer division points,
so its quotient model descends to the algebraic numbers. -/
private lemma j_algebraic_of_inclusion {L M : PeriodPair} (hle : L.lattice ≤ M.lattice)
    (h₂ : IsAlgebraic ℚ L.g₂) (h₃ : IsAlgebraic ℚ L.g₃) :
    IsAlgebraic ℚ (jInvariant M) := by
  apply mem_algebraicClosure_iff.mp
  refine (isogeny_model_descends L M hle (algebraicClosure ℚ ℂ).toSubfield
    (mem_algebraicClosure_iff.mpr h₂) (mem_algebraicClosure_iff.mpr h₃) ?_).2.2
  intro t ht hoff
  let _ := finite_periodQuotient L M hle
  let π := QuotientAddGroup.mk' (periodSubgroup L M)
  let p : M.lattice := ⟨t, ht⟩
  have hzero := addOrderOf_nsmul_eq_zero (π p)
  rw [← map_nsmul] at hzero
  have hmem : addOrderOf (π p) • t ∈ L.lattice :=
    (QuotientAddGroup.eq_zero_iff (addOrderOf (π p) • p)).mp hzero
  rw [nsmul_eq_mul] at hmem
  exact mem_algebraicClosure_iff.mpr (algebraic_torsion h₂ h₃ t _ (addOrderOf_pos _) hmem hoff)

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    {I : Fractional K} {L : PeriodPair}

private lemma scaled_ideal_periods (hL : IdealPeriods I 1 L) (s : ℂ) (hs : s ≠ 0) :
    IdealPeriods I s (scalePeriodPair L s hs) := by
  unfold IdealPeriods at *
  rw [lattice_scalePeriodPair, hL, Set.image_image]
  simp only [one_mul]

/-- For any nonzero `x ∈ I`, the lattice `x⁻¹ I` contains the integer ring.
Scale both by the normalizing factor for the integer lattice before descent. -/
lemma ideal_j_algebraic (hK : ImaginaryQuadratic K) (hI : I ≠ 0) (hL : IdealPeriods I 1 L) :
    IsAlgebraic ℚ (jInvariant L) := by
  obtain ⟨O, hO⟩ := fullIntegerLattice_exists_of_imaginaryQuadratic hK
  have hj := jInvariant_isAlgebraic_of_fullIntegerLattice hK.1 hO
  obtain ⟨N⟩ := weberNormalization_nonempty O (algebraicClosure ℚ ℂ)
    (latticeDiscriminant_ne_zero O) (mem_algebraicClosure_iff.mpr hj)
  obtain ⟨x, hx, hx₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (p := (I : Submodule (𝓞 K) K)) (by rwa [← FractionalIdeal.coe_zero,
      ne_eq, FractionalIdeal.coeToSubmodule_injective.eq_iff])
  have hx' : algebraMap K ℂ x ≠ 0 := (map_ne_zero (algebraMap K ℂ)).mpr hx₀
  let s := N.scale / algebraMap K ℂ x
  have hs : s ≠ 0 := div_ne_zero N.scale_ne_zero hx'
  rw [← jInvariant_scalePeriodPair L s hs]
  refine j_algebraic_of_inclusion (L := scalePeriodPair O N.scale N.scale_ne_zero) ?_
    (mem_algebraicClosure_iff.mp N.g₂_mem) (mem_algebraicClosure_iff.mp N.g₃_mem)
  intro z hz
  change z ∈ ((scalePeriodPair O N.scale N.scale_ne_zero).lattice : Set ℂ) at hz
  change z ∈ ((scalePeriodPair L s hs).lattice : Set ℂ)
  rw [lattice_scalePeriodPair, hO] at hz
  rw [scaled_ideal_periods hL s hs]
  obtain ⟨_, ⟨a, rfl⟩, rfl⟩ := hz
  refine ⟨(a : K) * x, (I : Submodule (𝓞 K) K).smul_mem a hx, ?_⟩
  dsimp only [s]
  rw [map_mul, mul_comm _ (algebraMap K ℂ x), ← mul_assoc, div_mul_cancel₀ _ hx']

/-- Normalize the differential of an ideal lattice so that the invariants
and all finite nonidentity torsion coordinates are algebraic. -/
lemma ideal_normalization (hK : ImaginaryQuadratic K) (hI : I ≠ 0) (hL : IdealPeriods I 1 L) :
    ∃ s : ℂ, s ≠ 0 ∧ ∃ M : PeriodPair, IdealPeriods I s M ∧ IsAlgebraic ℚ M.g₂ ∧
      IsAlgebraic ℚ M.g₃ ∧ (∀ (z : ℂ) (n : ℕ), 0 < n → (n : ℂ) * z ∈ M.lattice →
        z ∉ M.lattice → IsAlgebraic ℚ (M.weierstrassP z)) := by
  obtain ⟨N⟩ := weberNormalization_nonempty L (algebraicClosure ℚ ℂ)
    (latticeDiscriminant_ne_zero L) (mem_algebraicClosure_iff.mpr (ideal_j_algebraic hK hI hL))
  have h₂ := mem_algebraicClosure_iff.mp N.g₂_mem
  have h₃ := mem_algebraicClosure_iff.mp N.g₃_mem
  exact ⟨N.scale, N.scale_ne_zero, _, scaled_ideal_periods hL N.scale N.scale_ne_zero,
    h₂, h₃, algebraic_torsion h₂ h₃⟩

end TorsionFields.Combined
