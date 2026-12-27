import Research.Geometry.OpenDisk
import Research.Geometry.OpenDiskEscapeTorus

/-! Pull ordinary torsion primes back to the original coefficient ring and return map. -/
namespace TorsionFields.Geometry.OpenDisk
open IsLocalRing MvPowerSeries Rigidity.Chart Rigidity.InverseSpectrum PrimeSpectrum
open scoped Classical

section Reduction
variable {A B I : Type*} [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B]

private lemma reduction_map (ι : A →+* B) [IsLocalHom ι] (g : MvPowerSeries I A) :
    (g.map ι).map (residue B) = (g.map (residue A)).map (ResidueField.map ι) := by
  ext d
  rw [coeff_map, coeff_map, coeff_map, coeff_map, ResidueField.map_residue]

/-- A nonzero generator of the maximal ideal is a uniformizer by separatedness. -/
private lemma dvr_of_separated [IsDomain A] [IsHausdorff (maximalIdeal A) A] {π : A}
    (hπ : π ≠ 0) (hmax : maximalIdeal A = Ideal.span {π}) : IsDiscreteValuationRing A := by
  apply IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
  refine ⟨π, IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal _ hπ hmax, ?_⟩
  intro x hx
  have hf : FiniteMultiplicity π x := by
    unfold FiniteMultiplicity
    by_contra! h
    apply hx
    apply IsHausdorff.haus' (I := maximalIdeal A)
    intro n
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, hmax, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton]
    exact (pow_dvd_pow π (Nat.le_succ n)).trans (h n)
  obtain ⟨a, ha, hu⟩ := hf.exists_eq_pow_mul_and_not_dvd
  rw [← Ideal.mem_span_singleton, ← hmax, notMem_maximalIdeal] at hu
  exact ⟨multiplicity π x, hu.unit, ha.symm⟩
end Reduction

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [CharZero O] {J : Type} [Fintype J] (D : OpenDisk p O J)
  {O' : Type} [CommRing O']

/-- The arithmetic Frobenius already fixes the origin as a prime, even before
passing to the return map. -/
private lemma phi_origin : comap D.φ (origin O J) = origin O J := by
  apply PrimeSpectrum.ext
  ext g
  change constantCoeff (D.φ g) = 0 ↔ constantCoeff g = 0
  rw [D.center, map_eq_zero_iff D.σ D.σ.injective]

private lemma pullback_mem (ι : O →+* O') (hi : Function.Injective ι)
    {G : R O' J →+* R O' J} (hs : Function.Semiconj (MvPowerSeries.map ι) D.φ G)
    {n : ℕ} {S : Type} [CommRing S] [IsDomain S] (e : R O' J →+* S)
    (he : ∀ g, e ((G ^ n) g) = 0 ↔ constantCoeff g = 0) :
    (⟨RingHom.ker (e.comp (MvPowerSeries.map ι)), RingHom.ker_isPrime _⟩ : PrimeSpectrum (R O J)) ∈
      inverseOrbit D.f (origin O J) := by
  rw [f, inverseOrbit_pow D.phi_origin D.pos]
  refine ⟨n, ?_⟩
  rw [← comap_pow]
  apply PrimeSpectrum.ext
  ext g
  change e (((D.φ ^ n) g).map ι) = 0 ↔ constantCoeff g = 0
  have hpow : ((D.φ ^ n) g).map ι = (G ^ n) (g.map ι) := by
    rw [RingHom.coe_pow, RingHom.coe_pow]
    exact hs.iterate_right n g
  rw [hpow, he, constantCoeff_map, map_eq_zero_iff ι hi]

variable [IsDomain O']

/-- Regard both composites as algebra homomorphisms for the same twisted scalar map.
Equality on parameters then implies equality on the completed ring. -/
private lemma semiconj_map [IsDiscreteValuationRing O'] (ι : O →+* O') (τ : O' ≃+* O')
    (hc : ∀ a, τ (ι a) = ι (D.σ a))
    (G : R O' J →+* R O' J) (hC : ∀ a, G (C a) = C (τ a))
    (hX : ∀ j, G (X j) = (D.F j).map ι) : Function.Semiconj (MvPowerSeries.map ι) D.φ G := by
  let _ : Algebra O (R O' J) := (C.comp (ι.comp D.σ.toRingHom)).toAlgebra
  let L : R O J →ₐ[O] R O' J := ⟨(MvPowerSeries.map ι).comp D.φ, fun a => by
    change (D.φ (C a)).map ι = C (ι (D.σ a))
    rw [D.scalar, map_C]⟩
  let U : R O J →ₐ[O] R O' J := ⟨G.comp (MvPowerSeries.map ι), fun a => by
    change G ((C a).map ι) = C (ι (D.σ a))
    rw [map_C, hC, hc]⟩
  have heq : L = U := by
    apply Disk.seriesHom_ext
    · intro j
      change (D.F j).map ι ∈ maximalIdeal _
      rw [mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_constantCoeff, constantCoeff_map,
        D.F_zero, map_zero]
      exact not_isUnit_zero
    · intro j
      change (D.F j).map ι = G ((X j).map ι)
      rw [map_X, hX]
  exact fun g => DFunLike.congr_fun heq g

variable [IsLocalRing O'] [CharZero O'] [IsAdicComplete (maximalIdeal O') O']
  [Algebra (ZMod p) (ResidueField O')] [IsAlgClosure (ZMod p) (ResidueField O')]

/-- Some inverse image of the origin detects `h` even modulo `p` in an integrally
closed overring. The extension of coefficients need not have finite residue field. -/
theorem exists_escape (hp' : maximalIdeal O' = Ideal.span {(p : O')}) (τ : O' ≃+* O')
    (hτ : ∀ a, residue O' (τ a) = residue O' a ^ p) (ι : O →+* O') [IsLocalHom ι]
    (hi : Function.Injective ι) (hc : ∀ a, τ (ι a) = ι (D.σ a))
    {h : R O J} (hh : h.map (residue O) ≠ 0) :
    ∃ t, t ∈ inverseOrbit D.f (origin O J) ∧
      ∃ (S : Type) (_ : CommRing S) (_ : IsDomain S) (_ : IsIntegrallyClosed S)
        (e : R O J →+* S), RingHom.ker e = t.asIdeal ∧ e p ≠ 0 ∧ ¬ e p ∣ e h := by
  have := dvr_of_separated (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) hp'
  let F' := fun j => (D.F j).map ι
  have hz (j : J) : constantCoeff (F' j) = 0 := by
    rw [constantCoeff_map, D.F_zero, map_zero]
  have hr (j : J) : (F' j).map (residue O') = X j ^ p := by
    rw [reduction_map, D.F_reduce, map_pow, map_X]
  have hj : jacobian F' = p • ι.mapMatrix D.A := by
    rw [jacobian_map, ← RingHom.mapMatrix_apply, D.linear, map_nsmul]
  obtain ⟨H, K, hH, _, _, hG, hK, _, hHK, hKH⟩ :=
    exists_ordinary_chart hp' τ hτ hz hr hj (D.ordinary.map ι.mapMatrix)
  have hs := hasSubst_of_constantCoeff_zero hz
  let G := (substAlgHom (R := O') hs).toRingHom.comp (MvPowerSeries.map τ.toRingHom)
  have hg (g : R O' J) : G g = (g.map τ.toRingHom).subst F' := substAlgHom_apply hs _
  have hC (a : O') : G (C a) = C (τ a) := by rw [hg, map_C, subst_C]; rfl
  have hX (j : J) : G (X j) = (D.F j).map ι := by rw [hg, map_X, subst_X hs]
  have hne : (h.map ι).map (residue O') ≠ 0 := by
    rw [reduction_map]
    intro he
    apply hh
    ext d
    apply (ResidueField.map ι).injective
    rw [← coeff_map, he, map_zero, map_zero, map_zero]
  obtain ⟨n, S, _, _, _, e, he, hnp, hnd⟩ := Disk.exists_torus_evaluation hp' τ G hC hH
    (fun j => (hg (H j)).trans (hG j)) hK hHK hKH hne
  refine ⟨_, D.pullback_mem ι hi (D.semiconj_map ι τ hc G hC hX) e he,
    S, inferInstance, inferInstance, inferInstance, e.comp (MvPowerSeries.map ι), rfl, ?_, ?_⟩
  · rwa [RingHom.comp_apply, map_natCast]
  · rwa [RingHom.comp_apply, map_natCast, RingHom.comp_apply]

#print axioms exists_escape
end TorsionFields.Geometry.OpenDisk
