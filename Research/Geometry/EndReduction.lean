import Research.Geometry.EndReductionBase
import Research.Geometry.CompleteEnd
import Research.Geometry.CompletedPrime
import Research.Geometry.DiskTransferNoetherian
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-! Frobenius lifts, étaleness and inverse orbits on the completed residue disk. -/
namespace TorsionFields.Geometry.Disk
open IsLocalRing PrimeSpectrum Rigidity.InverseSpectrum

universe u
variable {R : Type u} [CommRing R] [IsLocalRing R]
local notation "R̂" => AdicCompletion (maximalIdeal R) R
local notation "ι̂" => algebraMap R R̂

/-- The completed map of a finite local homomorphism is étale at each source
point above a point of étaleness. The two rings need not be domains. -/
theorem map_etaleAt [IsNoetherianRing R] {S : Type u} [CommRing S] [IsLocalRing S]
    {f : R →+* S} [IsLocalHom f] (hf : f.Finite) {q : PrimeSpectrum S}
    {p : PrimeSpectrum (AdicCompletion (maximalIdeal S) S)}
    (hp : comap (algebraMap S (AdicCompletion (maximalIdeal S) S)) p = q)
    (he : EtaleAt f q) : EtaleAt (map f) p := by
  subst q
  let := f.toAlgebra
  let := (map f).toAlgebra
  have : IsScalarTower R S (AdicCompletion (maximalIdeal S) S) := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R R̂ (AdicCompletion (maximalIdeal S) S) :=
    .of_algebraMap_eq fun x ↦ (map_algebraMap f x).symm
  have := map_isPushout hf
  exact isEtaleAt_pushout (A := R) (B := S) (C := R̂) p he

variable {f : R →+* R} [IsLocalHom f] {π : R} {Q : ℕ}
  {q : PrimeSpectrum R} {p P : PrimeSpectrum (AdicCompletion (maximalIdeal R) R)}

theorem map_fix (hfix : f π = π) : map f (ι̂ π) = ι̂ π := by
  rw [map_algebraMap, hfix]

/-- A power congruence modulo the uniformizer holds on *all* disk functions. -/
theorem map_frobenius [IsNoetherianRing R] (hF : ∀ y, f y - y ^ Q ∈ Ideal.span {π})
    (x : R̂) : map f x - x ^ Q ∈ Ideal.span {ι̂ π} := by
  have := isNoetherianRing_adicCompletion (maximalIdeal R)
  refine frobenius_of_dense ι̂ (map f) exists_approx (fun y ↦ ?_) x
  rw [map_algebraMap, ← map_pow, ← map_sub, Ideal.mem_span_singleton]
  exact map_dvd ι̂ (Ideal.mem_span_singleton.mp (hF y))

/-- Contraction intertwines the actions on prime spectra. -/
theorem comap_map_semiconj (f : R →+* R) [IsLocalHom f] :
    Function.Semiconj (comap ι̂) (comap (map f)) (comap f) := by
  have h : (map f).comp ι̂ = ι̂.comp f := RingHom.ext (map_algebraMap f)
  intro x
  exact congrFun ((comap_comp _ _).symm.trans
    ((congrArg PrimeSpectrum.comap h).trans (comap_comp _ _))) x

theorem comap_mem_inverseOrbit (hp : comap ι̂ p = q) (hP : P ∈ inverseOrbit (map f) p) :
    comap ι̂ P ∈ inverseOrbit f q := by
  obtain ⟨n, hn⟩ := hP
  exact ⟨n, ((comap_map_semiconj f).iterate_right n P).symm.trans
    ((congrArg (comap ι̂) hn).trans hp)⟩

variable (O : Type*) [CommRing O] [IsLocalRing O] [IsPrecomplete (maximalIdeal O) O]
  [Algebra O R] [IsNoetherianRing R] [hqfin : Module.Finite O (R ⧸ q.asIdeal)]

include hqfin in
/-- Above a fixed prime finite over the complete base there is just one disk
prime, so it too is fixed. -/
theorem comap_map_fixed (hp : comap ι̂ p = q) (hq : comap f q = q) : comap (map f) p = p := by
  refine (eq_completedPrime q hqfin _ ?_).trans (eq_completedPrime q hqfin p hp).symm
  rw [comap_map_semiconj f p, hp, hq]

include hqfin in
/-- The whole inverse orbit pulls back along contraction. Uniqueness is needed
only over the endpoint, not over the intermediate primes. -/
theorem mem_inverseOrbit_map_iff (hp : comap ι̂ p = q) (P : PrimeSpectrum R̂) :
    P ∈ inverseOrbit (map f) p ↔ comap ι̂ P ∈ inverseOrbit f q := by
  refine ⟨comap_mem_inverseOrbit (f := f) hp, ?_⟩
  rintro ⟨n, hn⟩
  exact ⟨n, (eq_completedPrime q hqfin _ (((comap_map_semiconj f).iterate_right n P).trans hn)).trans
    (eq_completedPrime q hqfin p hp).symm⟩

include hqfin in
/-- Every inverse point of the original spectrum is obtained by contraction. -/
theorem image_inverseOrbit_map (hp : comap ι̂ p = q) :
    comap ι̂ '' inverseOrbit (map f) p = inverseOrbit f q := by
  have : Module.FaithfullyFlat R R̂ := .of_flat_of_isLocalHom
  have h : inverseOrbit (map f) p = comap ι̂ ⁻¹' inverseOrbit f q :=
    Set.ext (mem_inverseOrbit_map_iff (f := f) O hp)
  rw [h, Set.image_preimage_eq _ PrimeSpectrum.comap_surjective_of_faithfullyFlat]

#print axioms map_etaleAt
#print axioms map_fix
#print axioms map_frobenius
#print axioms comap_mem_inverseOrbit
#print axioms comap_map_fixed
#print axioms mem_inverseOrbit_map_iff
#print axioms image_inverseOrbit_map
end TorsionFields.Geometry.Disk
