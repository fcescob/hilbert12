import Research.Geometry.DiskTransferNoetherian
import Research.Geometry.JetLimits

/-! Passing from tests in the completed residue disk to jets and evaluations on
its local ring. The endomorphisms being tested need not act on the completion. -/
namespace TorsionFields.Geometry.Disk
open Filter IsLocalRing PrimeSpectrum TorsionFields.Rigidity.InverseSpectrum

variable {R : Type*} [CommRing R]

/-- A point over a finite section under any iterate of a finite endomorphism
has finite quotient over the base, for the original scalar action. -/
theorem finite_quotient_of_mem_inverseOrbit (O : Type*) [CommRing O] [Algebra O R]
    {f : R →+* R} {z P : PrimeSpectrum R} [Module.Finite O (R ⧸ z.asIdeal)]
    (hf : f.Finite) (hO : ∀ a, f (algebraMap O R a) = algebraMap O R a)
    (hP : P ∈ inverseOrbit f z) : Module.Finite O (R ⧸ P.asIdeal) := by
  obtain ⟨n, hn⟩ := hP
  rw [← comap_pow] at hn
  have hfn : (f ^ n).Finite := by
    clear hn
    induction n with
    | zero => rw [pow_zero]; exact RingHom.Finite.id R
    | succ n ih => rw [pow_succ, RingHom.mul_def]; exact ih.comp hf
  have hle : z.asIdeal ≤ P.asIdeal.comap (f ^ n) := (congrArg asIdeal hn.symm).le
  let g := Ideal.quotientMap P.asIdeal (f ^ n) hle
  have hg : g.Finite := by
    apply RingHom.Finite.of_comp_finite (f := Ideal.Quotient.mk z.asIdeal)
    dsimp only [g]
    rw [Ideal.quotientMap_comp_mk]
    exact (RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective).comp hfn
  have he : algebraMap O (R ⧸ P.asIdeal) = g.comp (algebraMap O (R ⧸ z.asIdeal)) := by
    apply RingHom.ext
    intro a
    have ha : (f ^ n) (algebraMap O R a) = algebraMap O R a :=
      (show Function.IsFixedPt f (algebraMap O R a) from hO a).iterate n
    rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply O R (R ⧸ P.asIdeal),
      IsScalarTower.algebraMap_apply O R (R ⧸ z.asIdeal), Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.algebraMap_eq]
    exact (congrArg (Ideal.Quotient.mk P.asIdeal) ha).symm
  rw [← RingHom.finite_algebraMap, he]
  exact hg.comp (RingHom.finite_algebraMap.mpr inferInstance)

variable [IsLocalRing R] [IsNoetherianRing R] [Finite (ResidueField R)]
  {ι : Type*} {l : Filter ι} {u : ι → R →+* R} {z : PrimeSpectrum R}
local notation "C" => AdicCompletion (maximalIdeal R) R
local notation "jR" => algebraMap R C

/-- Finite tests for congruences on a possibly noncomplete local ring, using
an intersection computed *inside* the completion. -/
private lemma finite_tests_of_completion {B : Type*} (I : B → Ideal C) (J : Ideal R)
    (hle : (⨅ b, I b) ≤ J.map jR) (n : ℕ) :
    ∃ (s : Finset B) (k : ℕ), ∀ x : R, (∀ b ∈ s, jR x ∈ I b ⊔ maximalIdeal C ^ k) →
      x ∈ J ⊔ maximalIdeal R ^ n := by
  have := isNoetherianRing_adicCompletion (maximalIdeal R)
  have : Finite (ResidueField C) :=
    Finite.of_surjective _ (AdicCompletion.residueField_map_bijective R).surjective
  have : Module.FaithfullyFlat R C := .of_flat_of_isLocalHom
  obtain ⟨s, k, hs⟩ := finite_tests_for_iInf I n
  refine ⟨s, k, fun x hx => ?_⟩
  have h : jR x ∈ (J ⊔ maximalIdeal R ^ n).map jR := by
    rw [Ideal.map_sup, Ideal.map_pow, ← AdicCompletion.maximalIdeal_eq_map]
    exact sup_le_sup_right hle _ (hs _ hx)
  rw [← Ideal.mem_comap, Ideal.comap_map_eq_self_of_faithfullyFlat] at h
  exact h

/-- Density on the completed disk suffices for control of jets on the local
ring. Only the contractions of the completed test primes are used. -/
theorem jetsTendstoId_of_completed_density {p : PrimeSpectrum C} {S : Set (PrimeSpectrum C)}
    (hjet : ∀ n : ℕ, genericJetIdeal p n ≤ (genericJetIdeal z n).map jR)
    (hd : (vanishingIdeal S).map (algebraMap C (Localization.AtPrime p.asIdeal)) = ⊥)
    (h : ∀ P ∈ S, ∀ a, ∀ᶠ i in l, u i a - a ∈ (comap jR P).asIdeal) :
    JetsTendstoId z l u := by
  have := isNoetherianRing_adicCompletion (maximalIdeal R)
  have hle : (⨅ P : S, P.val.asIdeal) ≤ ⨅ n, genericJetIdeal p n := by
    rw [iInf_subtype, iInf_genericJetIdeal]
    exact (Ideal.map_eq_bot_iff_le_ker _).mp hd
  apply jetsTendstoId_iff_pointwise.mpr
  intro n k a
  obtain ⟨s, m, hs⟩ := finite_tests_of_completion (fun P : S => P.val.asIdeal)
    (genericJetIdeal z n) (hle.trans ((iInf_le _ n).trans (hjet n))) k
  have ht : ∀ᶠ i in l, ∀ P ∈ s, jR (u i a - a) ∈ P.val.asIdeal ⊔ maximalIdeal C ^ m :=
    (eventually_all_finset s).mpr fun P _ =>
      (h P P.property a).mono fun _ hi => Submodule.mem_sup_left hi
  exact ht.mono fun _ hi => hs _ hi

omit [IsNoetherianRing R] [Finite (ResidueField R)] in
private lemma map_genericJetIdeal_le {p : PrimeSpectrum C} (hp : comap jR p = z) (n : ℕ) :
    (genericJetIdeal z n).map jR ≤ genericJetIdeal p n := by
  have he : z.asIdeal = p.asIdeal.comap jR := congrArg asIdeal hp.symm
  let g := Localization.localRingHom z.asIdeal p.asIdeal jR he
  have : IsLocalHom g := Localization.isLocalHom_localRingHom _ _ _ _
  apply Ideal.map_le_iff_le_comap.mpr
  intro x hx
  have h := Ideal.mem_map_of_mem g (Ideal.mem_comap.mp hx)
  rw [Ideal.map_pow] at h
  rw [Ideal.mem_comap, genericJetIdeal, Ideal.mem_comap,
    ← Localization.localRingHom_to_map _ _ _ he]
  exact Ideal.pow_right_mono (map_maximalIdeal_le g) n h

variable [IsDomain (AdicCompletion (maximalIdeal R) R)]

/-- A domain completion suffices for generic jets to detect the whole adic
action. This direction requires no Frobenius, étaleness or section finiteness. -/
theorem jetsTendstoId_iff_adic_of_completion_domain :
    JetsTendstoId z l u ↔ ∀ k : ℕ, ∀ᶠ i in l, ∀ a, u i a - a ∈ maximalIdeal R ^ k := by
  refine ⟨fun h k => ?_, fun h _ k => (h k).mono fun _ hi a => Submodule.mem_sup_right (hi a)⟩
  have : Module.FaithfullyFlat R C := .of_flat_of_isLocalHom
  obtain ⟨p, hp⟩ := comap_surjective_of_faithfullyFlat (B := C) z
  have := isNoetherianRing_adicCompletion (maximalIdeal R)
  have hle : (⨅ n, genericJetIdeal p n) ≤ (⊥ : Ideal R).map jR := by
    have hinj := IsLocalization.injective (Localization.AtPrime p.asIdeal)
      p.asIdeal.primeCompl_le_nonZeroDivisors
    rw [iInf_genericJetIdeal, (RingHom.injective_iff_ker_eq_bot _).mp hinj]
    exact bot_le
  obtain ⟨s, m, hs⟩ := finite_tests_of_completion (genericJetIdeal p) ⊥ hle k
  have ht : ∀ᶠ i in l, ∀ n ∈ s, ∀ a, u i a - a ∈ genericJetIdeal z n ⊔ maximalIdeal R ^ m :=
    (eventually_all_finset s).mpr fun n _ => h n m
  rw [bot_sup_eq] at hs
  refine ht.mono fun i hi a => hs _ fun n hn => ?_
  have hmem := Ideal.mem_map_of_mem jR (hi n hn a)
  rw [Ideal.map_sup, Ideal.map_pow, ← AdicCompletion.maximalIdeal_eq_map] at hmem
  exact sup_le_sup_right (map_genericJetIdeal_le hp n) _ hmem

variable {A : Type*} [CommRing A] [IsLocalRing A]

/-- Every local evaluation in the disk converges, uniformly on functions. -/
theorem eval_of_completion_domain (h : JetsTendstoId z l u) (e : R →+* A) [IsLocalHom e]
    (k : ℕ) : ∀ᶠ i in l, ∀ a, e (u i a) - e a ∈ maximalIdeal A ^ k := by
  refine ((jetsTendstoId_iff_adic_of_completion_domain.mp h) k).mono fun _ hi a => ?_
  have ha := Ideal.mem_map_of_mem e (hi a)
  rw [map_sub, Ideal.map_pow] at ha
  exact Ideal.pow_right_mono (map_maximalIdeal_le e) k ha

/-- A recurring value at a separated local evaluation must be the original value. -/
theorem eval_eq_of_frequently_of_completion_domain [IsHausdorff (maximalIdeal A) A]
    (h : JetsTendstoId z l u) (e : R →+* A) [IsLocalHom e] {a : R} {b : A}
    (hb : ∃ᶠ i in l, e (u i a) = b) : b = e a := by
  rw [IsHausdorff.eq_iff_smodEq (I := maximalIdeal A)]
  intro k
  obtain ⟨i, hi, hk⟩ := (hb.and_eventually (eval_of_completion_domain h e k)).exists
  simpa only [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem, hi] using hk a

/-- An eventually constant image of a disk point equals that point. -/
theorem eq_of_eventually_constant_of_completion_domain [l.NeBot] [IsHausdorff (maximalIdeal A) A]
    (h : JetsTendstoId z l u) (e : R →+* A) [IsLocalHom e] {e' : R →+* A}
    (he : ∀ᶠ i in l, e.comp (u i) = e') : e' = e := by
  ext a
  exact eval_eq_of_frequently_of_completion_domain h e
    (he.mono fun _ hi => DFunLike.congr_fun hi a).frequently

#print axioms finite_quotient_of_mem_inverseOrbit
#print axioms jetsTendstoId_of_completed_density
#print axioms jetsTendstoId_iff_adic_of_completion_domain
#print axioms eval_of_completion_domain
#print axioms eq_of_eventually_constant_of_completion_domain
end TorsionFields.Geometry.Disk
