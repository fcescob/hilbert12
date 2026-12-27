import Research.Geometry.JetEigenLimit
import Research.Geometry.DiskTransfer
import Nyll.ClassFieldTheory.GlobalClassFieldTheory.ClassFieldAxiom.IdeleClassPowerLocalUnitQuotient.FinitePlaceCompletionInstances

/-! Two families of pullbacks may agree on individual inverse points without
either family fixing them. Compare their differences in the completed disk;
no inverse to either pullback, or action on the completion, is needed. -/
namespace TorsionFields.Geometry.Disk
open Filter IsLocalRing PrimeSpectrum Rigidity.InverseSpectrum
open scoped Topology

variable {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
  {f : R →+* R} [IsLocalHom f] {z : PrimeSpectrum R} {Q : ℕ}
  {ι : Type*} {l : Filter ι}

section Comparison
variable (O : Type) [CommRing O] [IsLocalRing O] [IsPrecomplete (maximalIdeal O) O]
  [Algebra O R] [hzfin : Module.Finite O (R ⧸ z.asIdeal)] [Finite (ResidueField R)]
  {π : O} (hf : f.Finite) (hinj : Function.Injective f)
  (hO : ∀ a, f (algebraMap O R a) = algebraMap O R a)
  (hπ : algebraMap O R π ∈ maximalIdeal R) (hQ : 1 < Q)
  (hF : ∀ x, f x - x ^ Q ∈ Ideal.span {algebraMap O R π})
  (hπz : algebraMap O R π ∉ z.asIdeal) (hsection : comap f z = z) (het : EtaleAt f z)
  (hd : IsDomain (AdicCompletion (maximalIdeal (Localization.AtPrime z.asIdeal))
    (Localization.AtPrime z.asIdeal)))
include hf hinj hO hπ hQ hF hπz hsection het hd
local notation "C" => AdicCompletion (maximalIdeal R) R
local notation "jR" => algebraMap R C

private theorem inverse_le_jet_map (j : ℕ) :
    (⨅ P : inverseOrbit f z, P.val.asIdeal.map jR) ≤ (genericJetIdeal z j).map jR := by
  have := isNoetherianRing_adicCompletion (maximalIdeal R)
  let p := completedPrime z hzfin
  have hi : (⨅ P : inverseOrbit f z, P.val.asIdeal.map jR) ≤
      vanishingIdeal (inverseOrbit (map f) p) := by
    refine le_iInf fun P => le_iInf fun hP => ?_
    obtain ⟨P₀, hP₀, h⟩ := (mem_inverseOrbit_map_iff_extension O hf hO P).mp hP
    exact (iInf_le (fun A : inverseOrbit f z => A.val.asIdeal.map jR) ⟨P₀, hP₀⟩).trans h.ge
  have hp := comap_completedPrime z hzfin
  rw [← genericJetIdeal_completedAtPrime O z p (congrArg asIdeal hp.symm) j]
  have hker := (Ideal.map_eq_bot_iff_le_ker _).mp
    (frobenius_inverse_density_completed O hf hinj hO hπ hQ hF hπz hsection het hd)
  refine (hi.trans hker).trans ?_
  rw [← iInf_genericJetIdeal]
  exact iInf_le _ j

/-- Apply this to `d i = u i a - v i a`. The eventual agreement may depend
both on the inverse point and on the function being pulled back. -/
theorem jet_difference_of_inverse {d : ι → R}
    (h : ∀ P ∈ inverseOrbit f z, ∀ᶠ i in l, d i ∈ P.asIdeal) (j k : ℕ) :
    ∀ᶠ i in l, d i ∈ genericJetIdeal z j ⊔ maximalIdeal R ^ k := by
  have := isNoetherianRing_adicCompletion (maximalIdeal R)
  have : Finite (ResidueField C) :=
    Finite.of_surjective _ (AdicCompletion.residueField_map_bijective R).surjective
  have : Module.FaithfullyFlat R C := .of_flat_of_isLocalHom
  have hle := inverse_le_jet_map O hf hinj hO hπ hQ hF hπz hsection het hd j
  obtain ⟨s, m, hs⟩ := finite_tests_for_iInf (fun P : inverseOrbit f z => P.val.asIdeal.map jR) k
  have ht : ∀ᶠ i in l, ∀ P ∈ s, jR (d i) ∈ P.val.asIdeal.map jR ⊔ maximalIdeal C ^ m :=
    (eventually_all_finset s).mpr fun P _ => (h P P.property).mono fun _ hi =>
      Submodule.mem_sup_left (Ideal.mem_map_of_mem _ hi)
  filter_upwards [ht] with i hi
  have hmem : jR (d i) ∈ (genericJetIdeal z j ⊔ maximalIdeal R ^ k).map jR := by
    rw [Ideal.map_sup, Ideal.map_pow, ← AdicCompletion.maximalIdeal_eq_map]
    exact sup_le_sup_right hle _ (hs _ hi)
  rwa [← Ideal.mem_comap, Ideal.comap_map_eq_self_of_faithfullyFlat] at hmem

/-- Exact agreement on all inverse points implies equality on every tangent
vector at the section, including when the completed disk has other components. -/
theorem dual_eq_of_inverse {F : Type} [Field F] [Algebra O F] [IsFractionRing O F]
    (e : R →+* O) (hz : z.asIdeal = RingHom.ker e) (t : R →+* DualNumber F)
    (hred : (Dual.reduce F).comp t = (algebraMap O F).comp e) {u v : R →+* R}
    (h : ∀ P ∈ inverseOrbit f z, ∀ a, u a - v a ∈ P.asIdeal) : t.comp u = t.comp v := by
  have : Module.FaithfullyFlat R C := .of_flat_of_isLocalHom
  have hle := inverse_le_jet_map O hf hinj hO hπ hQ hF hπz hsection het hd 2
  apply RingHom.ext
  intro a
  have ha : jR (u a - v a) ∈ (genericJetIdeal z 2).map jR :=
    hle ((Submodule.mem_iInf _).mpr fun P => Ideal.mem_map_of_mem _ (h P P.property a))
  rw [← Ideal.mem_comap, Ideal.comap_map_eq_self_of_faithfullyFlat] at ha
  exact (RingHom.sub_mem_ker_iff t).mp (genericJetIdeal_two_le_ker e t hz hred ha)
end Comparison

section Completion
open NumberField
variable {D : Type} [Field D] [NumberField D] (w : Place D)
local notation "F" => w.adicCompletion D
local notation "O" => (w.adicCompletionIntegers D : Type)

lemma adicCompletionIntegers_complete : IsAdicComplete (maximalIdeal O) O :=
  ValuationTheory.Valuations.rankOneDiscreteValuationSubring_isAdicComplete
    (K := w.adicCompletion D) (Gamma := WithZero (Multiplicative ℤ))

lemma adicCompletionIntegers_finite_residue : Finite (ResidueField O) :=
  GlobalClassFieldTheory.ClassFieldAxiom.finitePlaceAdicCompletion_residueFinite w

/-- Convergence of the difference of derivatives for two moving families,
in the canonical topology of the target completion. -/
theorem tendsto_derivative_difference_of_inverse [Algebra O R]
    (e : R →+* O) (he : e.comp (algebraMap O R) = RingHom.id O)
    (hz : z.asIdeal = RingHom.ker e) (t : R →+* DualNumber F)
    (ht : t.comp (algebraMap O R) = (Dual.base F).comp (algebraMap O F))
    (hred : (Dual.reduce F).comp t = (algebraMap O F).comp e)
    {π : O} (hf : f.Finite) (hinj : Function.Injective f)
    (hO : ∀ a, f (algebraMap O R a) = algebraMap O R a)
    (hπ : algebraMap O R π ∈ maximalIdeal R) (hQ : 1 < Q)
    (hF : ∀ x, f x - x ^ Q ∈ Ideal.span {algebraMap O R π})
    (hπz : algebraMap O R π ∉ z.asIdeal) (hsection : comap f z = z) (het : EtaleAt f z)
    (hd : IsDomain (AdicCompletion (maximalIdeal (Localization.AtPrime z.asIdeal))
      (Localization.AtPrime z.asIdeal))) {u v : ι → R →+* R}
    (h : ∀ P ∈ inverseOrbit f z, ∀ a, ∀ᶠ i in l, u i a - v i a ∈ P.asIdeal) (a : R) :
    Tendsto (fun i => (t (u i a)).snd - (t (v i a)).snd) l (𝓝 0) := by
  have := adicCompletionIntegers_complete w
  have := adicCompletionIntegers_finite_residue w
  have := IsLocalHom.of_surjective e (fun x => ⟨algebraMap O R x, DFunLike.congr_fun he x⟩)
  have : Finite (ResidueField R) := Finite.of_injective _ (ResidueField.map e).injective
  have := finite_section_quotient e hz he
  refine tendsto_of_integral_congruent w fun b hb => ?_
  obtain ⟨k, hk⟩ := dual_jet_precision e hz t hred he ht 1 hb
  have hj := jet_difference_of_inverse O hf hinj hO hπ hQ hF hπz hsection het hd
    (d := fun i => u i a - v i a) (fun P hP => h P hP a) 2 k
  filter_upwards [hj] with i hi
  simpa only [one_mul, map_sub, TrivSqZeroExt.snd_sub, sub_zero] using hk _ hi
end Completion

#print axioms jet_difference_of_inverse
#print axioms dual_eq_of_inverse
#print axioms tendsto_derivative_difference_of_inverse
end TorsionFields.Geometry.Disk
