import Research.AdjacentRank
import Research.DimensionBridge
import Research.ResidueEnd

/-! Formal inverse density using only the integral ring and the section prime.
The vertical Frobenius degree is computed down a longest chain of primes.
In particular no smoothness, reducedness or normality of the special fiber,
Cohen structure theorem or numerical degree assumption is needed. -/
namespace TorsionFields.Rigidity.InverseSpectrum
open PrimeSpectrum IsLocalRing

variable {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
  [Finite (ResidueField R)] {f : R →+* R} {π : R} {Q : ℕ}
  (hf : f.Finite) (hinj : Function.Injective f) (hπ : π ∈ maximalIdeal R)
  (hfix : f π = π) (hQ : 1 < Q) (hF : ∀ x, f x - x ^ Q ∈ Ideal.span {π})

private lemma nat_eq_of_dim_eq {i j : ℕ} (h : (i : WithBot ℕ∞) = j) : i = j := by
  have h' : (i : ℕ∞) = j := WithBot.coe_injective h
  exact_mod_cast h'

include hf hinj hfix hQ hF in
/-- The Frobenius degree on a vertical residue field, including singular points. -/
theorem verticalDegree {P : PrimeSpectrum R} (hp : π ∈ P.asIdeal) {d : ℕ}
    (hd : ringKrullDim (R ⧸ P.asIdeal) = ↑d) : residueDegree f P = Q ^ d := by
  induction d using Nat.strong_induction_on generalizing P with
  | h d ih =>
    have hp' := verticalFixed hfix hQ hF P hp
    by_cases h : P.asIdeal = maximalIdeal R
    · have hmax : IsMax P := by rw [PrimeSpectrum.isMax_iff,h]; infer_instance
      have hz : ringKrullDim (R ⧸ P.asIdeal) = ↑(Order.coheight P) := by
        rw [ringKrullDim_quotient,Order.coheight_eq_krullDim_Ici]
        rfl
      rw [Order.coheight_eq_zero.mpr hmax] at hz
      have hd0 : d = 0 := nat_eq_of_dim_eq (hd.symm.trans hz)
      rw [hd0,pow_zero,degreeAtMax h hp']
    have hlt : P.asIdeal < maximalIdeal R := lt_of_le_of_ne (le_maximalIdeal P.isPrime.ne_top) h
    obtain ⟨ν,hν,hn⟩ := Set.not_subset.mp hlt.not_ge
    obtain ⟨T,ht,hνT,e,he,he'⟩ := degreeStep hν hn
    have hde : d = e + 1 := nat_eq_of_dim_eq (hd.symm.trans he')
    have htπ : π ∈ T.asIdeal := ht.le hp
    have hspan : Ideal.span {π} ≤ P.asIdeal := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hp)
    have hpow : f ν - ν ^ Q ∈ P.asIdeal := hspan (hF ν)
    rw [adjacentDegree hf hinj hp' (verticalFixed hfix hQ hF T htπ) ht hνT hn
      (Nat.zero_lt_of_lt hQ) hpow, ih e (by omega) htπ he, hde, pow_succ']

include hf hinj hπ hfix hQ hF in
/-- At horizontal singleton fibers the first adjacent step (cut by `π`) costs
no degree. Each successive vertical step contributes the factor `Q`. -/
theorem horizontalDegree {z : PrimeSpectrum R} (hz : π ∉ z.asIdeal) : DegreeFormula f z Q := by
  intro P hp hP
  obtain ⟨T,ht,hπT,d,hd,hd'⟩ := degreeStep hπ (show π ∉ P.asIdeal from fun h => hz (hp h))
  refine ⟨d,hd',?_⟩
  have he := adjacentDegree hf hinj hP (verticalFixed hfix hQ hF T hπT) ht hπT
    (fun h => hz (hp h)) (show 0 < 1 by decide) (by rw [hfix,pow_one,sub_self]; exact Ideal.zero_mem _)
  rw [he,one_mul,verticalDegree hf hinj hfix hQ hF hπT hd]

include hf hinj hπ hfix hQ hF in
/-- The vanishing ideal of all inverse points vanishes in the section stalk.
This is the local algebra conclusion before passing to the characteristic-zero jets. -/
theorem frobenius_inverse_density {z : PrimeSpectrum R} [IsDomain (Localization.AtPrime z.asIdeal)]
    (hz : π ∉ z.asIdeal) (hsection : comap f z = z) (he : EtaleAt f z) :
    (vanishingIdeal (inverseOrbit f z)).map (algebraMap R (Localization.AtPrime z.asIdeal)) = ⊥ := by
  refine inverseOrbit_density hf hinj hsection he hQ fun n hn => ?_
  have hfn : (f ^ n).Finite := by
    clear hn
    induction n with
    | zero => rw [pow_zero]; exact RingHom.Finite.id R
    | succ n ih => rw [pow_succ, RingHom.mul_def]; exact ih.comp hf
  exact horizontalDegree hfn (hinj.iterate n) hπ ((show Function.IsFixedPt f π from hfix).iterate n)
    (one_lt_pow₀ hQ hn.ne') (verticalIterate hF n) hz

#print axioms frobenius_inverse_density
end TorsionFields.Rigidity.InverseSpectrum
