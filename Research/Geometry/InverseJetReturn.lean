import Research.Geometry.DiskTransfer

/-! Return branches in a possibly reducible formal disk. A fixed power
fixes every component, so each inverse point lies on a component passing
through the section. Comparison from jets needs no normality, smoothness
or irreducibility hypothesis on the model or the section. -/
noncomputable section
namespace TorsionFields.Geometry.Disk
open IsLocalRing PrimeSpectrum Filter TorsionFields.Rigidity.InverseSpectrum
open scoped Classical

section Components
variable {R : Type*} [CommRing R] [IsNoetherianRing R] {z : PrimeSpectrum R}
  {f : R →+* R}

lemma inverse_contains_kernel (hf : f.Finite) (hi : Function.Injective f)
    (hz : comap f z = z) {P : PrimeSpectrum R} (hP : P ∈ inverseOrbit f z) :
    RingHom.ker (algebraMap R (Localization.AtPrime z.asIdeal)) ≤ P.asIdeal := by
  obtain ⟨k,hk,hfix⟩ := exists_totallyFixed_iterate (S := Set.univ) hf hi (fun _ => Iff.rfl)
  obtain ⟨J,hJ,hJP⟩ := Ideal.exists_minimalPrimes_le (J := P.asIdeal) bot_le
  let M : PrimeSpectrum R := ⟨J,hJ.1.1⟩
  have he := (hfix M (.inr (isMin_iff.mpr hJ))).fixed
  rw [← inverseOrbit_pow hz hk] at hP
  obtain ⟨n,hn⟩ := hP
  have hm : Monotone (PrimeSpectrum.comap (f ^ k)) := fun _ _ h => Ideal.comap_mono h
  have hle : M ≤ z := by
    have hb := hm.iterate n (show M ≤ P from hJP)
    have e : (PrimeSpectrum.comap (f ^ k))^[n] M = M :=
      (show Function.IsFixedPt (PrimeSpectrum.comap (f ^ k)) M from he).iterate n
    rwa [e,hn] at hb
  let L := Localization.AtPrime z.asIdeal
  have : M.asIdeal.IsPrime := hJ.1.1
  have h : Ideal.under R (⊥ : Ideal L) ≤ M.asIdeal :=
    le_trans (Ideal.comap_mono bot_le) (Ideal.under_map_of_isLocalizationAtPrime (S := L)
      z.asIdeal (p := M.asIdeal) hle).le
  rw [RingHom.ker_eq_comap_bot]
  exact h.trans hJP
end Components

variable (O : Type*) [CommRing O] [IsLocalRing O] [IsPrecomplete (maximalIdeal O) O]
  {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Algebra O R]
  {f : R →+* R} [IsLocalHom f] {z : PrimeSpectrum R} [hzfin : Module.Finite O (R ⧸ z.asIdeal)]
  [Finite (ResidueField R)] {ι : Type*} {l : Filter ι} {u : ι → R →+* R}
local notation "C" => AdicCompletion (maximalIdeal R) R
local notation "j" => algebraMap R C

/-- The order of the iterate and the prime itself may be arbitrary. Only
finite dominance of the fixed return, not étaleness, is used here. -/
lemma jets_on_inverse (hf : f.Finite) (hi : Function.Injective f)
    (hO : ∀ a, f (algebraMap O R a) = algebraMap O R a) (hz : comap f z = z)
    (h : JetsTendstoId z l u)
    {P : PrimeSpectrum R} (hP : P ∈ inverseOrbit f z) (n : ℕ) :
    ∀ᶠ i in l, ∀ a, u i a - a ∈ P.asIdeal ⊔ maximalIdeal R ^ n := by
  have := isNoetherianRing_adicCompletion (maximalIdeal R)
  have : Finite (ResidueField C) :=
    Finite.of_surjective _ (AdicCompletion.residueField_map_bijective R).surjective
  have : Module.FaithfullyFlat R C := .of_flat_of_isLocalHom
  let p := completedPrime z hzfin
  have hp : comap j p = z := comap_completedPrime z hzfin
  let Q := completedPrime P (finite_quotient_of_mem_inverseOrbit O hf hO hP)
  have hQ : Q ∈ inverseOrbit (map f) p :=
    (mem_inverseOrbit_map_iff_extension O hf hO _).mpr ⟨P,hP,rfl⟩
  have hle : (⨅ b, genericJetIdeal p b) ≤ P.asIdeal.map j := by
    rw [iInf_genericJetIdeal]
    exact inverse_contains_kernel (map_finite hf) (map_injective hf hi)
      (comap_map_fixed O hp hz) hQ
  obtain ⟨s,m,hs⟩ := finite_tests_for_iInf (genericJetIdeal p) n
  filter_upwards [(eventually_all_finset s).mpr (fun b _ => h b m)] with i hi a
  have hmem : j (u i a - a) ∈ (P.asIdeal ⊔ maximalIdeal R ^ n).map j := by
    rw [Ideal.map_sup,Ideal.map_pow,← AdicCompletion.maximalIdeal_eq_map]
    apply sup_le_sup_right hle _
    refine hs _ fun b hb => ?_
    rw [genericJetIdeal_completedAtPrime O z p (congrArg asIdeal hp.symm),
      AdicCompletion.maximalIdeal_eq_map,← Ideal.map_pow,← Ideal.map_sup]
    exact Ideal.mem_map_of_mem _ (hi b hb a)
  rwa [← Ideal.mem_comap,Ideal.comap_map_eq_self_of_faithfullyFlat] at hmem

/-- A recurring image at an inverse point is forced by the limiting jets,
even if other formal components pass through the same special point. -/
theorem eq_on_inverse_of_jets (hf : f.Finite) (hi : Function.Injective f)
    (hO : ∀ a, f (algebraMap O R a) = algebraMap O R a) (hz : comap f z = z)
    (h : JetsTendstoId z l u)
    {P : PrimeSpectrum R} (hP : P ∈ inverseOrbit f z)
    {A : Type*} [CommRing A] (e : R →+* A) (he : RingHom.ker e = P.asIdeal)
    {e' : R →+* A} (h' : ∃ᶠ i in l, e.comp (u i) = e') : e' = e := by
  ext a
  obtain ⟨i,hi'⟩ := h'.exists
  rw [← hi',RingHom.comp_apply]
  apply (RingHom.sub_mem_ker_iff e).mp
  rw [he]
  let q := Ideal.Quotient.mk P.asIdeal
  have := IsLocalRing.of_surjective' q Ideal.Quotient.mk_surjective
  have := IsLocalHom.of_surjective q Ideal.Quotient.mk_surjective
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [← Ideal.mem_bot,← Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal (R ⧸ P.asIdeal))
    Ideal.IsPrime.ne_top']
  refine (Submodule.mem_iInf _).mpr fun n => ?_
  obtain ⟨b,hb,hb'⟩ := (h'.and_eventually (jets_on_inverse O hf hi hO hz h hP n)).exists
  have hdiff : u i a - u b a ∈ P.asIdeal := by
    rw [← he,RingHom.sub_mem_ker_iff]
    exact DFunLike.congr_fun (hi'.trans hb.symm) a
  have hdiff' := Ideal.Quotient.eq_zero_iff_mem.mpr hdiff
  have heval := Ideal.mem_map_of_mem q (hb' a)
  rw [Ideal.map_sup,Ideal.map_quotient_self,bot_sup_eq,Ideal.map_pow] at heval
  rw [← sub_add_sub_cancel (u i a) (u b a) a,map_add,hdiff',zero_add]
  exact Ideal.pow_right_mono (map_maximalIdeal_le q) n heval

#print axioms inverse_contains_kernel
#print axioms jets_on_inverse
#print axioms eq_on_inverse_of_jets
end TorsionFields.Geometry.Disk
