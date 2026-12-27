import Research.Geometry.DiskTransferBase
import Research.Geometry.CompletedDomainPrime
import Research.Geometry.EndReduction

/-! Inverse-point comparison at a stalk. Density is proved in the completed
residue disk, not in the original spectrum. Only its localization at the
section has to be a domain for the forward implication. -/
namespace TorsionFields.Geometry.Disk
open Filter IsLocalRing PrimeSpectrum TorsionFields.Rigidity.InverseSpectrum

variable (O : Type*) [CommRing O] [IsLocalRing O] [IsPrecomplete (maximalIdeal O) O]
  {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Algebra O R]
  {f : R →+* R} [IsLocalHom f] {z : PrimeSpectrum R} [hzfin : Module.Finite O (R ⧸ z.asIdeal)]
local notation "R̂" => AdicCompletion (maximalIdeal R) R
local notation "ι̂" => algebraMap R R̂

/-- The completed inverse orbit consists exactly of the extensions of the
original inverse primes. In particular there are no extra formal points in
any of these finite fibers. -/
theorem mem_inverseOrbit_map_iff_extension (hf : f.Finite)
    (hO : ∀ a, f (algebraMap O R a) = algebraMap O R a) (P : PrimeSpectrum R̂) :
    P ∈ inverseOrbit (map f) (completedPrime z hzfin) ↔
      ∃ P₀ ∈ inverseOrbit f z, P.asIdeal = P₀.asIdeal.map ι̂ := by
  rw [mem_inverseOrbit_map_iff O (comap_completedPrime z hzfin)]
  constructor
  · intro hP
    exact ⟨comap ι̂ P, hP, asIdeal_eq_map_of_comap_eq _
      (finite_quotient_of_mem_inverseOrbit O hf hO hP) P rfl⟩
  · rintro ⟨P₀, hP₀, he⟩
    have he' : P = completedPrime P₀ (finite_quotient_of_mem_inverseOrbit O hf hO hP₀) :=
      PrimeSpectrum.ext he
    rw [he', comap_completedPrime]
    exact hP₀

variable [Finite (ResidueField R)] {π : O} {Q : ℕ}
  (hf : f.Finite) (hinj : Function.Injective f)
  (hO : ∀ a, f (algebraMap O R a) = algebraMap O R a)
  (hπ : algebraMap O R π ∈ maximalIdeal R) (hQ : 1 < Q)
  (hF : ∀ x, f x - x ^ Q ∈ Ideal.span {algebraMap O R π})
  (hz : algebraMap O R π ∉ z.asIdeal) (hsection : comap f z = z) (he : EtaleAt f z)
  (hd : IsDomain (AdicCompletion (maximalIdeal (Localization.AtPrime z.asIdeal))
    (Localization.AtPrime z.asIdeal)))

include hf hinj hO hπ hQ hF hz hsection he hd

/-- Inverse density in the completed disk from hypotheses on the local ring
and the completed generic local ring at the section. -/
theorem frobenius_inverse_density_completed :
    (vanishingIdeal (inverseOrbit (map f) (completedPrime z hzfin))).map
      (algebraMap R̂ (Localization.AtPrime (completedPrime z hzfin).asIdeal)) = ⊥ := by
  have := isNoetherianRing_adicCompletion (maximalIdeal R)
  have : Finite (ResidueField R̂) :=
    Finite.of_surjective _ (AdicCompletion.residueField_map_bijective R).surjective
  have hp := comap_completedPrime z hzfin
  have := isDomain_completedAtPrime O z (completedPrime z hzfin) (congrArg asIdeal hp.symm) hd
  have hπ' : ι̂ (algebraMap O R π) ∈ maximalIdeal R̂ :=
    map_maximalIdeal_le ι̂ (Ideal.mem_map_of_mem _ hπ)
  have hz' : ι̂ (algebraMap O R π) ∉ (completedPrime z hzfin).asIdeal := by
    rw [← Ideal.mem_comap, ← comap_asIdeal, hp]
    exact hz
  exact frobenius_inverse_density (map_finite hf) (map_injective hf hinj) hπ'
    (map_fix (hO π)) hQ (map_frobenius hF) hz' (comap_map_fixed O hp hsection)
    (map_etaleAt hf hp he)

/-- Pointwise eventual agreement at each inverse point forces convergence on
all generic jets, uniformly in the function at every fixed order and precision.
Neither completeness nor a domain hypothesis on the local ring is required. -/
theorem frobenius_inverse_jets_of_completion {ι : Type*} {l : Filter ι} {u : ι → R →+* R}
    (h : ∀ P ∈ inverseOrbit f z, ∀ a, ∀ᶠ i in l, u i a - a ∈ P.asIdeal) :
    JetsTendstoId z l u := by
  have hp := comap_completedPrime z hzfin
  refine jetsTendstoId_of_completed_density
    (fun n => (genericJetIdeal_completedAtPrime O z _ (congrArg asIdeal hp.symm) n).le)
    (frobenius_inverse_density_completed O hf hinj hO hπ hQ hF hz hsection he hd) ?_
  intro P hP a
  obtain ⟨P₀, hP₀, heq⟩ := (mem_inverseOrbit_map_iff_extension O hf hO P).mp hP
  rw [comap_asIdeal, heq]
  exact (h P₀ hP₀ a).mono fun _ hi => Ideal.le_comap_map hi

#print axioms mem_inverseOrbit_map_iff_extension
#print axioms frobenius_inverse_density_completed
#print axioms frobenius_inverse_jets_of_completion
end TorsionFields.Geometry.Disk
