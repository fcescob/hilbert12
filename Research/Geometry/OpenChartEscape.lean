import Research.Geometry.OpenChartEscapeTaylor
import Research.Geometry.OpenChartPoint
import Research.Geometry.OpenDiskEscape
import Research.Geometry.OpenDiskFinite
import Research.Geometry.WittDVR

/-! A single inverse subtree of an ordinary chart avoids the zero locus of any
section with nonzero germ at the centre. -/
namespace TorsionFields.Geometry
open AlgebraicGeometry CategoryTheory NumberField IsLocalRing OpenDisk Rigidity.InverseSpectrum
open scoped WittDVR

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [CharZero O] {J : Type} [Fintype J]

/-- Remove the common power of the uniformizer before passing to the residue series. -/
private lemma primitive_part (D : OpenDisk p O J) {h : R O J} (hh : h ≠ 0) :
    ∃ (g : R O J) (b : ℕ), h = (p : R O J) ^ b * g ∧ g.map (residue O) ≠ 0 := by
  have := NoZeroDivisors.to_isDomain (R O J)
  have hp : ¬ IsUnit (p : R O J) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, map_natCast, ← mem_nonunits_iff,
      ← mem_maximalIdeal, D.hp]
    exact Ideal.mem_span_singleton_self _
  obtain ⟨g, hg, hnd⟩ := (FiniteMultiplicity.of_not_isUnit hp hh).exists_eq_pow_mul_and_not_dvd
  refine ⟨g, _, hg, fun hz => ?_⟩
  have hd (d : J →₀ ℕ) : (p : O) ∣ MvPowerSeries.coeff d g := by
    rw [← Ideal.mem_span_singleton, ← D.hp, ← residue_eq_zero_iff, ← MvPowerSeries.coeff_map,
      hz, map_zero]
  choose f hf using hd
  refine hnd ⟨f, ?_⟩
  ext d
  rw [← map_natCast (MvPowerSeries.C (σ := J) (R := O))]
  exact (hf d).trans (MvPowerSeries.coeff_C_mul d (f : R O J) _).symm

private lemma mem_basicOpen_stalk {X : Scheme.{0}} {x : X} {U : X.Opens} (hx : x ∈ U)
    (s : Γ(X, U)) (P : Spec (X.presheaf.stalk x)) :
    X.fromSpecStalk x P ∈ X.basicOpen s ↔ X.presheaf.germ U x hx s ∉ P.asIdeal := by
  rw [← Scheme.Hom.mem_preimage, Scheme.preimage_basicOpen, Scheme.fromSpecStalk_app hx,
    CommRingCat.comp_apply, CommRingCat.comp_apply, Scheme.basicOpen_res, basicOpen_eq_of_affine]
  have hp : P ∈ X.fromSpecStalk x ⁻¹ᵁ U := (specializes_closedPoint P).mem_open
    (X.fromSpecStalk x ⁻¹ᵁ U).isOpen (by
      change X.fromSpecStalk x (closedPoint _) ∈ U
      rwa [Scheme.fromSpecStalk_closedPoint])
  exact and_iff_right hp

namespace Model.OpenChart
variable {K : Type} [Field K] [NumberField K] {Y : Model K} {v : Place K}
  [IsAdicComplete (maximalIdeal O) O]

/-- Test the basic open at a chart prime by the Taylor series of the germ. -/
theorem image_mem_basicOpen_iff (C : Y.OpenChart v p O J) {U : Y.X.Opens}
    (hq : C.q C.y ∈ U) (h : Γ(Y.X, U)) (x : PrimeSpectrum (R O J)) :
    C.image x ∈ Y.X.basicOpen h ↔ C.taylor (Y.X.presheaf.germ U _ hq h) ∉ x.asIdeal := by
  change (C.chart.formalPoint ≫ C.q) x ∈ Y.X.basicOpen h ↔ _
  rw [← C.sp_taylor]
  exact mem_basicOpen_stalk hq h (ReturnComparison.sp C.taylor x)

/-- Choose one branch on which neither the primitive part nor the removed power
of `p` vanishes. No affineness or global nonvanishing hypothesis on `U` is needed. -/
theorem exists_escape {k : Type} [Field k] [CharP k p] [Finite k]
    (C : Y.OpenChart v p (WittVector p k) J) (hσ : C.D.σ = WittVector.frobeniusEquiv p k)
    {U : Y.X.Opens} (hq : C.q C.y ∈ U) (h : Γ(Y.X, U)) (hh : Y.X.presheaf.germ U _ hq h ≠ 0) :
    ∃ t, t ∈ inverseOrbit C.D.f (OpenDisk.origin (WittVector p k) J) ∧
      ∀ x ∈ inverseOrbit C.D.f t, C.image x ∈ Y.X.basicOpen h := by
  obtain ⟨g, b, hg, hne⟩ := primitive_part C.D ((map_ne_zero_iff _ C.taylor_injective).mpr hh)
  obtain ⟨t, ht, S, _, _, _, e, hk, hp, hnd⟩ := C.D.exists_escape
    (WittDVR.maximalIdeal_eq p (AlgebraicClosure k))
    (WittVector.frobeniusEquiv p (AlgebraicClosure k)) (WittDVR.residue_frobenius p _)
    (WittDVR.toClosure p k) (WittDVR.toClosure_injective p k)
    (fun a => by rw [hσ]; exact WittDVR.frobenius_toClosure p k a) hne
  refine ⟨t, ht, fun x hx => ?_⟩
  rw [C.image_mem_basicOpen_iff hq, hg]
  have hgn : g ∉ x.asIdeal := notMem_of_not_dvd_of_mem_inverseOrbit C.D.f_finite
    (map_natCast C.D.f p) C.D.q_gt_one C.D.f_frob hk hp hnd hx
  intro hv
  have hpx := x.isPrime.mem_of_pow_mem b ((x.isPrime.mem_or_mem hv).resolve_right hgn)
  obtain ⟨n, hn⟩ := hx
  rw [← comap_pow] at hn
  apply hp
  rw [← RingHom.mem_ker, hk, ← hn, PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, map_natCast]
  exact hpx

#print axioms image_mem_basicOpen_iff
#print axioms exists_escape
end Model.OpenChart
end TorsionFields.Geometry
