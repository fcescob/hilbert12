import Research.Geometry.CompletedDomain
import Research.Geometry.CompletedPrime
import Research.Geometry.DiskTransferNoetherian

/-! Comparison at a finite section before and after completion at the closed point. -/
namespace TorsionFields.Geometry.Disk

open IsLocalRing PrimeSpectrum TorsionFields.Rigidity.InverseSpectrum

variable (O : Type*) [CommRing O] [IsLocalRing O] [IsPrecomplete (maximalIdeal O) O]
  {R : Type*} [CommRing R] [Algebra O R] [IsLocalRing R] [IsNoetherianRing R]

local notation "ι̂" => algebraMap R (AdicCompletion (maximalIdeal R) R)

variable (q : PrimeSpectrum R) [hq : Module.Finite O (R ⧸ q.asIdeal)]
  (q' : PrimeSpectrum (AdicCompletion (maximalIdeal R) R))
  (h : q.asIdeal = q'.asIdeal.comap (algebraMap R (AdicCompletion (maximalIdeal R) R)))

include hq h

private theorem bijective_completedPrimePowMap (n : ℕ) :
    Function.Bijective (quotientPowMap ι̂ h.le n) := by
  have he := eq_completedPrime q hq q' (PrimeSpectrum.ext h.symm)
  subst q'
  exact completion_quotientMap_pow_bijective q.asIdeal hq n

/-- The order `< n` local jets agree via the map induced by completion. -/
noncomputable def localizedQuotientPowEquiv_completedAtPrime (n : ℕ) :
    (Localization.AtPrime q.asIdeal ⧸ maximalIdeal (Localization.AtPrime q.asIdeal) ^ n) ≃+*
    (Localization.AtPrime q'.asIdeal ⧸ maximalIdeal (Localization.AtPrime q'.asIdeal) ^ n) :=
  RingEquiv.ofBijective _ (bijective_localizedQuotientPowMap ι̂ q q' h n
    (bijective_completedPrimePowMap O q q' h n))

/-- Completing at the closed point does not change the completed local ring at a
prime whose quotient is finite over the precomplete base. -/
noncomputable def completedLocalizationEquiv_completedAtPrime :
    AdicCompletion (maximalIdeal (Localization.AtPrime q.asIdeal)) (Localization.AtPrime q.asIdeal) ≃+*
    AdicCompletion (maximalIdeal (Localization.AtPrime q'.asIdeal))
      (Localization.AtPrime q'.asIdeal) :=
  completedLocalizationEquiv ι̂ q q' h (bijective_completedPrimePowMap O q q' h)

/-- The completed disk need not be a domain: only the localization at the section
is asserted to be one. -/
theorem isDomain_completedAtPrime
    (hd : IsDomain (AdicCompletion (maximalIdeal (Localization.AtPrime q.asIdeal))
      (Localization.AtPrime q.asIdeal))) : IsDomain (Localization.AtPrime q'.asIdeal) := by
  have := isNoetherianRing_adicCompletion (maximalIdeal R)
  exact isDomain_localization_of_bijective ι̂ q q' h (bijective_completedPrimePowMap O q q' h) hd

theorem comap_genericJetIdeal_completedAtPrime (n : ℕ) :
    (genericJetIdeal q' n).comap ι̂ = genericJetIdeal q n :=
  comap_genericJetIdeal_of_bijective ι̂ q q' h n (bijective_completedPrimePowMap O q q' h n)

theorem genericJetIdeal_completedAtPrime (n : ℕ) :
    genericJetIdeal q' n = (genericJetIdeal q n).map ι̂ :=
  genericJetIdeal_of_bijective_of_map_eq ι̂ q q' h
    (asIdeal_eq_map_of_comap_eq q hq q' h.symm).symm n (bijective_completedPrimePowMap O q q' h n)

#print axioms localizedQuotientPowEquiv_completedAtPrime
#print axioms completedLocalizationEquiv_completedAtPrime
#print axioms isDomain_completedAtPrime
#print axioms comap_genericJetIdeal_completedAtPrime
#print axioms genericJetIdeal_completedAtPrime

end TorsionFields.Geometry.Disk
