import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.RingTheory.Etale.Locus
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.LocalRing.Etale
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-! Component primes of the closure of a completely invariant set, and density at a section. -/

namespace TorsionFields.Rigidity.InverseSpectrum

open Function PrimeSpectrum

variable {R : Type*} [CommRing R] {S : Set (PrimeSpectrum R)} {p : PrimeSpectrum R}

/-- Generic points of the irreducible components of `closure S`, in the ambient spectrum. -/
def components (S : Set (PrimeSpectrum R)) : Set (PrimeSpectrum R) :=
  {p | Minimal (· ∈ closure S) p}

private theorem mem_closure_iff : p ∈ closure S ↔ vanishingIdeal S ≤ p.asIdeal := by
  rw [← zeroLocus_vanishingIdeal_eq_closure, mem_zeroLocus, SetLike.coe_subset_coe]

theorem mem_components_iff : p ∈ components S ↔ p.asIdeal ∈ (vanishingIdeal S).minimalPrimes := by
  constructor
  · intro hp
    refine ⟨⟨p.isPrime, mem_closure_iff.mp hp.1⟩, ?_⟩
    intro J hJ hle
    exact @hp.2 ⟨J, hJ.1⟩ (mem_closure_iff.mpr hJ.2) hle
  · intro hp
    exact ⟨mem_closure_iff.mpr hp.1.2, fun q hq hle ↦
      hp.2 ⟨q.isPrime, mem_closure_iff.mp hq⟩ hle⟩

theorem exists_component_le (hp : p ∈ closure S) : ∃ q ∈ components S, q ≤ p := by
  obtain ⟨J, hJ, hle⟩ := Ideal.exists_minimalPrimes_le (mem_closure_iff.mp hp)
  exact ⟨⟨J, hJ.1.1⟩, mem_components_iff.mpr hJ, hle⟩

variable [IsNoetherianRing R]

theorem components_finite (S : Set (PrimeSpectrum R)) : (components S).Finite :=
  Set.Finite.of_injOn (f := PrimeSpectrum.asIdeal) (fun _ hp ↦ mem_components_iff.mp hp)
    (fun _ _ _ _ h ↦ PrimeSpectrum.ext h) ((vanishingIdeal S).finite_minimalPrimes_of_isNoetherianRing R)

/-- Deleting all the other components leaves a neighbourhood of `p` in `closure S`. -/
theorem mem_closure_inter_component (hp : p ∈ components S) :
    p ∈ closure (S ∩ closure {p}) := by
  let T := components S \ {p}
  have hT : T.Finite := (components_finite S).sdiff
  have hsub : S ⊆ closure (S ∩ closure {p}) ∪ ⋃ q ∈ T, closure {q} := by
    intro x hx
    obtain ⟨q, hq, hqx⟩ := exists_component_le (subset_closure hx)
    have hxq := (le_iff_mem_closure q x).mp hqx
    by_cases h : q = p
    · exact .inl (subset_closure ⟨hx, h ▸ hxq⟩)
    · exact .inr (Set.mem_iUnion₂.mpr ⟨q, ⟨hq, h⟩, hxq⟩)
  have hclosed : IsClosed (⋃ q ∈ T, closure {q}) :=
    hT.isClosed_biUnion (fun _ _ ↦ isClosed_closure)
  rcases closure_minimal hsub (isClosed_closure.union hclosed) hp.1 with h | h
  · exact h
  · obtain ⟨q, hq, hqp⟩ := Set.mem_iUnion₂.mp h
    exact (hq.2 (Minimal.eq_of_le hp hq.1.1 ((le_iff_mem_closure q p).mpr hqp))).elim

private theorem strictMono_comap {A B : Type*} [CommRing A] [CommRing B]
    {f : A →+* B} (hf : f.IsIntegral) : StrictMono (comap f) := by
  let := f.toAlgebra
  have : Algebra.IsIntegral A B := ⟨hf⟩
  intro x y hxy
  exact Ideal.IsIntegral.under_lt_under (R := A) ((asIdeal_lt_asIdeal x y).mpr hxy)

/-- A point over a component generic point is itself a component generic point. Closedness
lifts the dense part of the component; incomparability identifies the lift of its generic point. -/
theorem mem_components_of_comap_mem {f : R →+* R} (hf : f.IsIntegral)
    (hS : ∀ x, comap f x ∈ S ↔ x ∈ S) (hp : comap f p ∈ components S) : p ∈ components S := by
  have hc := isClosedMap_comap_of_isIntegral f hf
  have hs := strictMono_comap hf
  have him : S ∩ closure {comap f p} ⊆ comap f '' (closure S ∩ closure {p}) := by
    rintro x ⟨hx, hxp⟩
    rw [← Set.image_singleton] at hxp
    obtain ⟨y, hy, rfl⟩ := hc.closure_image_subset _ hxp
    exact ⟨y, ⟨subset_closure ((hS y).mp hx), hy⟩, rfl⟩
  obtain ⟨y, ⟨hy, hpy⟩, he⟩ := closure_minimal him
    (hc _ (isClosed_closure.inter isClosed_closure)) (mem_closure_inter_component hp)
  have e : p = y := ((le_iff_mem_closure p y).mpr hpy).eq_or_lt.resolve_right
    (fun h ↦ (hs h).ne he.symm)
  refine ⟨e.symm ▸ hy, ?_⟩
  have hforward : Set.MapsTo (comap f) S S := fun x hx ↦ (hS x).mpr hx
  intro q hq hqp
  have hle := hp.2 (hforward.closure (continuous_comap f) hq) (hs.monotone hqp)
  exact (hqp.eq_or_lt.resolve_right (fun h ↦ (hs h).not_ge hle)).ge

private theorem bijOn_of_backward {X : Type*} {u : X → X} {T : Set X}
    (hu : Surjective u) (hT : T.Finite) (hb : u ⁻¹' T ⊆ T) : Set.BijOn u T T := by
  have hsurj : T ⊆ u '' T := by
    intro x hx
    obtain ⟨y, rfl⟩ := hu x
    exact ⟨y, hb hx, rfl⟩
  have h := hT.eq_of_subset_of_encard_le hsurj (Set.encard_image_le u T)
  exact (hT.surjOn_iff_bijOn_of_mapsTo (Set.mapsTo_iff_image_subset.mpr h.ge)).mp hsurj

private theorem backward_iterate {X : Type*} {u : X → X} {T : Set X}
    (hb : u ⁻¹' T ⊆ T) (n : ℕ) : u^[n] ⁻¹' T ⊆ T := by
  induction n with
  | zero => exact Set.Subset.rfl
  | succ n ih => exact fun _ hx ↦ hb (ih hx)

variable {f : R →+* R}

/-- The uniqueness assertion concerns the whole spectrum, not just the finite set of components. -/
theorem permutes_components (hf : f.Finite) (hinj : Injective f)
    (hS : ∀ x, comap f x ∈ S ↔ x ∈ S) :
    Set.BijOn (comap f) (components S) (components S) ∧
      ∀ p ∈ components S, ∃! q, comap f q = p := by
  have hb : comap f ⁻¹' components S ⊆ components S := fun _ h ↦
    mem_components_of_comap_mem hf.to_isIntegral hS h
  have hu := hf.to_isIntegral.comap_surjective hinj
  have hbij := bijOn_of_backward hu (components_finite S) hb
  refine ⟨hbij, ?_⟩
  intro p hp
  obtain ⟨q, hq, rfl⟩ := hbij.surjOn hp
  exact ⟨q, rfl, fun y hy ↦ hbij.injOn (hb (show comap f y ∈ components S from hy.symm ▸ hp)) hq hy⟩

/-- The entire fiber of `Spec f` over `p` consists of `p` itself. -/
def TotallyFixed (f : R →+* R) (p : PrimeSpectrum R) : Prop :=
  ∀ q, comap f q = p ↔ q = p

omit [IsNoetherianRing R] in
theorem TotallyFixed.fixed (hp : TotallyFixed f p) : comap f p = p := (hp p).mpr rfl

omit [IsNoetherianRing R] in
theorem comap_pow (f : R →+* R) (n : ℕ) : comap (f ^ n) = (comap f)^[n] := by
  induction n with
  | zero => rw [pow_zero, RingHom.one_def, comap_id]; rfl
  | succ n ih => rw [pow_succ, RingHom.mul_def, comap_comp, ih, iterate_succ']

/-- A single positive power works simultaneously for the components of `closure S` and of
`Spec R`. In particular both sets of primes have singleton fibers for this same power. -/
theorem exists_totallyFixed_iterate (hf : f.Finite) (hinj : Injective f)
    (hS : ∀ x, comap f x ∈ S ↔ x ∈ S) :
    ∃ n : ℕ, 0 < n ∧ ∀ p, p ∈ components S ∨ IsMin p → TotallyFixed (f ^ n) p := by
  let T := components S ∪ components (Set.univ : Set (PrimeSpectrum R))
  have hT : T.Finite := (components_finite S).union (components_finite _)
  have hb : comap f ⁻¹' T ⊆ T := fun _ h ↦ Or.imp
    (mem_components_of_comap_mem hf.to_isIntegral hS)
    (mem_components_of_comap_mem hf.to_isIntegral (fun _ ↦ Iff.rfl)) h
  have hbij := bijOn_of_backward (hf.to_isIntegral.comap_surjective hinj) hT hb
  let := hT.fintype
  let n := (Fintype.card T).factorial
  have hfix : ∀ x ∈ T, (comap f)^[n] x = x := by
    intro x hx
    have he := injective_iff_iterate_factorial_card_eq_id.mp hbij.bijective.1
    rw [hbij.mapsTo.iterate_restrict] at he
    exact congrArg Subtype.val (congrFun he ⟨x, hx⟩)
  refine ⟨n, Nat.factorial_pos _, ?_⟩
  intro p hp q
  have hpT : p ∈ T := hp.imp_right fun h ↦ by simpa [components, Minimal, IsMin] using h
  rw [comap_pow]
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ hfix p hpT⟩
  have hq : q ∈ T := backward_iterate hb n (show (comap f)^[n] q ∈ T from h.symm ▸ hpT)
  exact (hfix q hq).symm.trans h

section Degree

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]

/-- Étaleness at a *source* point. Specifying the algebra structure matters for endomorphisms. -/
abbrev EtaleAt (g : A →+* B) (q : PrimeSpectrum B) : Prop :=
  letI := g.toAlgebra
  Algebra.IsEtaleAt A q.asIdeal

/-- The degree of the residue field extension at `q`, i.e. `[κ(q) : g κ(g⁻¹ q)]`. -/
noncomputable def residueDegree (g : A →+* B) (q : PrimeSpectrum B) : ℕ :=
  letI := g.toAlgebra
  q.asIdeal.inertiaDeg A

private theorem etaleAt_comp {g : A →+* B} {h : B →+* C} {q : PrimeSpectrum C}
    (hg : EtaleAt g (comap h q)) (hh : EtaleAt h q) : EtaleAt (h.comp g) q := by
  let := g.toAlgebra
  let := h.toAlgebra
  let := (h.comp g).toAlgebra
  have : IsScalarTower A B C := .of_algebraMap_eq fun _ ↦ rfl
  have : q.asIdeal.LiesOver (comap h q).asIdeal := ⟨rfl⟩
  have : Algebra.IsEtaleAt A (comap h q).asIdeal := hg
  have : Algebra.IsEtaleAt B q.asIdeal := hh
  exact Algebra.IsEtaleAt.comp (R := A) (comap h q).asIdeal q.asIdeal

omit [IsNoetherianRing R] in
theorem EtaleAt.pow (he : EtaleAt f p) (hfix : comap f p = p) (n : ℕ) :
    EtaleAt (f ^ n) p := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact Algebra.FormallyEtale.of_isLocalization p.asIdeal.primeCompl
  | succ n ih =>
    rw [pow_succ', RingHom.mul_def]
    exact etaleAt_comp (hfix.symm ▸ ih) he

variable [IsNoetherianRing A] [Algebra A B] [Module.Finite A B] [FaithfulSMul A B]

/-- A singleton étale fiber identifies the target stalk of the finite module with the
localization at its unique source point. Its free rank is the residue degree. -/
private theorem free_and_rank {x : PrimeSpectrum A} {q : PrimeSpectrum B}
    (hq : ∀ y, comap (algebraMap A B) y = x ↔ y = q) (he : Algebra.IsEtaleAt A q.asIdeal) :
    x ∈ Module.freeLocus A B ∧ q.asIdeal.inertiaDeg A = Module.rankAtStalk B x := by
  have hover : q.asIdeal.LiesOver x.asIdeal :=
    ⟨congrArg PrimeSpectrum.asIdeal ((hq q).mpr rfl).symm⟩
  have hsingle : x.asIdeal.primesOver B = {q.asIdeal} := by
    ext J
    constructor
    · rintro ⟨hJ, hJx⟩
      exact congrArg PrimeSpectrum.asIdeal ((hq ⟨J, hJ⟩).mp (PrimeSpectrum.ext hJx.1.symm))
    · rintro rfl
      exact ⟨q.isPrime, hover⟩
  let Ax := Localization.AtPrime x.asIdeal
  let Bq := Localization.AtPrime q.asIdeal
  let := Localization.AtPrime.algebraOfLiesOver x.asIdeal q.asIdeal
  have : IsLocalization (Algebra.algebraMapSubmonoid B x.asIdeal.primeCompl) Bq := by
    refine (IsLocalization.iff_of_le_of_exists_dvd _ q.asIdeal.primeCompl ?_ ?_).mpr
      (inferInstanceAs (IsLocalization q.asIdeal.primeCompl Bq))
    · rintro _ ⟨a, ha, rfl⟩
      exact fun ha' ↦ ha (hover.1.symm ▸ (show a ∈ q.asIdeal.under A from ha'))
    · intro b hb
      obtain ⟨a, ha, hba⟩ :=
        Ideal.exists_notMem_dvd_algebraMap_of_primesOver_eq_singleton hsingle b hb
      exact ⟨algebraMap A B a, ⟨a, ha, rfl⟩, hba⟩
  let l := (IsScalarTower.toAlgHom A B Bq).toLinearMap
  have : IsLocalizedModule x.asIdeal.primeCompl l := isLocalizedModule_iff_isLocalization.mpr
    (by assumption)
  have : Module.Finite Ax Bq := Localization.finite_of_primesOver_eq_singleton hsingle
  have : FaithfulSMul Ax Bq := by
    rw [faithfulSMul_iff_algebraMap_injective, Localization.AtPrime.algebraMap_eq]
    exact Localization.localRingHom_injective_of_primesOver_eq_singleton hsingle
  have : Algebra.Etale Ax Bq :=
    ⟨.localization_base x.asIdeal.primeCompl, Algebra.FinitePresentation.of_finiteType.mp
      inferInstance⟩
  refine ⟨(Module.mem_freeLocus_of_isLocalization x Ax Bq l).mpr
    Module.free_of_flat_of_isLocalRing, ?_⟩
  have e := (IsLocalizedModule.iso x.asIdeal.primeCompl l).extendScalarsOfIsLocalization
    x.asIdeal.primeCompl Ax
  rw [Ideal.inertiaDeg_eq x.asIdeal q.asIdeal, ← IsLocalRing.finrank_eq_finrank_residueField]
  exact e.finrank_eq.symm

omit [Algebra A B] [Module.Finite A B] [FaithfulSMul A B] in
/-- Compare two singleton fibers below an étale source point. No global flatness is needed. -/
theorem residueDegree_eq_of_le {g : A →+* B} (hg : g.Finite) (hinj : Injective g)
    {z q r : PrimeSpectrum B} (he : EtaleAt g z) (hrq : r ≤ q) (hqz : q ≤ z)
    (hq : ∀ y, comap g y = comap g q ↔ y = q)
    (hr : ∀ y, comap g y = comap g r ↔ y = r) :
    residueDegree g r = residueDegree g q := by
  let := g.toAlgebra
  have : Module.Finite A B := hg
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr hinj
  have : Algebra.FinitePresentation A B := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : Module.FinitePresentation A B := Module.finitePresentation_of_finite A B
  have het : ∀ x ≤ z, Algebra.IsEtaleAt A x.asIdeal := fun x hx ↦
    ((le_iff_specializes x z).mp hx).mem_open Algebra.isOpen_etaleLocus he
  obtain ⟨hfr, er⟩ := free_and_rank (x := comap g r) hr (het r (hrq.trans hqz))
  obtain ⟨hfq, eq⟩ := free_and_rank (x := comap g q) hq (het q hqz)
  have hsp : (⟨comap g r, hfr⟩ : Module.freeLocus A B) ⤳ ⟨comap g q, hfq⟩ :=
    (subtype_specializes_iff _ _).mpr (((le_iff_specializes r q).mp hrq).map (continuous_comap g))
  exact er.trans ((hsp.map Module.isLocallyConstant_rankAtStalk_freeLocus.continuous).eq.trans
    eq.symm)

end Degree

section Density

variable {z : PrimeSpectrum R} {Q : ℕ}

/-- The local degree formula needed at the two invariant primes. The exponent is one less
than the actual Krull dimension of the quotient, not an ambient dimension bound. -/
def DegreeFormula (f : R →+* R) (z : PrimeSpectrum R) (Q : ℕ) : Prop :=
  ∀ p ≤ z, TotallyFixed f p → ∃ d : ℕ,
    ringKrullDim (R ⧸ p.asIdeal) = ↑(d + 1) ∧ residueDegree f p = Q ^ d

omit [IsNoetherianRing R] in
private theorem quotient_dim (p : PrimeSpectrum R) :
    ringKrullDim (R ⧸ p.asIdeal) = ↑(Order.coheight p) := by
  rw [ringKrullDim_quotient, Order.coheight_eq_krullDim_Ici]
  rfl

/-- Comparable, totally fixed primes below an étale point must coincide under the degree
formula: the singleton fibers have the same rank, but a strict inclusion drops dimension. -/
theorem eq_of_totallyFixed_of_le (hf : f.Finite) (hinj : Injective f) (he : EtaleAt f z)
    (hQ : 1 < Q) (hdeg : DegreeFormula f z Q) {m : PrimeSpectrum R}
    (hm : TotallyFixed f m) (hp : TotallyFixed f p) (hmp : m ≤ p) (hpz : p ≤ z) : m = p := by
  have h := residueDegree_eq_of_le hf hinj he hmp hpz
    (by rw [hp.fixed]; exact hp) (by rw [hm.fixed]; exact hm)
  obtain ⟨d, hd, ed⟩ := hdeg m (hmp.trans hpz) hm
  obtain ⟨e, he', ee⟩ := hdeg p hpz hp
  have hde : d = e := Nat.pow_right_injective hQ (ed.symm.trans (h.trans ee))
  rw [hde, quotient_dim] at hd
  rw [quotient_dim] at he'
  have hco : Order.coheight m = Order.coheight p := WithBot.coe_injective (hd.trans he'.symm)
  have hfin : Order.coheight p < ⊤ := by
    have hnat : Order.coheight p = ↑(e + 1) := WithBot.coe_injective he'
    exact hnat.symm ▸ ENat.natCast_lt_top _
  exact hmp.eq_or_lt.resolve_right fun hlt ↦ (Order.coheight_strictAnti hlt hfin).ne hco.symm

omit [IsNoetherianRing R] in
private theorem map_minimal_eq_bot [IsDomain (Localization.AtPrime z.asIdeal)]
    (hp : IsMin p) (hpz : p ≤ z) :
    p.asIdeal.map (algebraMap R (Localization.AtPrime z.asIdeal)) = ⊥ := by
  let L := Localization.AtPrime z.asIdeal
  let m := comap (algebraMap R L) (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum L)
  have hmp : m ≤ p := calc
    m.asIdeal ≤ (p.asIdeal.map (algebraMap R L)).under R := Ideal.comap_mono bot_le
    _ = p.asIdeal := Ideal.under_map_of_isLocalizationAtPrime z.asIdeal hpz
  exact eq_bot_iff.mpr (Ideal.map_le_iff_le_comap.mpr (hp hmp))

omit [IsNoetherianRing R] in
private theorem finite_pow (hf : f.Finite) (n : ℕ) : (f ^ n).Finite := by
  induction n with
  | zero => rw [pow_zero]; exact RingHom.Finite.id R
  | succ n ih => rw [pow_succ, RingHom.mul_def]; exact ih.comp hf

/-- Density at a section. The hypotheses on the section are local: its localization is
a domain, the endomorphism fixes it, and the map is étale there. The numerical input is
the degree formula for the iterates on totally fixed primes below the section. -/
theorem map_vanishingIdeal_eq_bot [IsDomain (Localization.AtPrime z.asIdeal)]
    (hf : f.Finite) (hinj : Injective f) (hS : ∀ x, comap f x ∈ S ↔ x ∈ S)
    (hz : z ∈ closure S) (hfix : comap f z = z) (he : EtaleAt f z)
    (hQ : 1 < Q) (hdeg : ∀ n : ℕ, 0 < n → DegreeFormula (f ^ n) z (Q ^ n)) :
    (vanishingIdeal S).map (algebraMap R (Localization.AtPrime z.asIdeal)) = ⊥ := by
  obtain ⟨p, hp, hpz⟩ := exists_component_le hz
  obtain ⟨J, hJ, hJp⟩ := Ideal.exists_minimalPrimes_le (J := p.asIdeal) bot_le
  let m : PrimeSpectrum R := ⟨J, hJ.1.1⟩
  have hm : IsMin m := isMin_iff.mpr hJ
  obtain ⟨n, hn, htot⟩ := exists_totallyFixed_iterate hf hinj hS
  have heq : m = p := eq_of_totallyFixed_of_le (finite_pow hf n) (hinj.iterate n)
    (he.pow hfix n) (one_lt_pow₀ hQ hn.ne') (hdeg n hn)
    (htot m (.inr hm)) (htot p (.inl hp)) hJp hpz
  exact eq_bot_iff.mpr ((Ideal.map_mono (mem_components_iff.mp hp).1.2).trans
    (map_minimal_eq_bot (heq ▸ hm) hpz).le)

/-- All inverse images of a section prime, including the section itself. -/
def inverseOrbit (f : R →+* R) (z : PrimeSpectrum R) : Set (PrimeSpectrum R) :=
  {x | ∃ n : ℕ, (comap f)^[n] x = z}

omit [IsNoetherianRing R] in
theorem inverseOrbit_invariant (hfix : comap f z = z) (x : PrimeSpectrum R) :
    comap f x ∈ inverseOrbit f z ↔ x ∈ inverseOrbit f z := by
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n + 1, hn⟩
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [← iterate_succ_apply, iterate_succ_apply', hn, hfix]

omit [IsNoetherianRing R] in
theorem inverseOrbit_pow (hfix : comap f z = z) {n : ℕ} (hn : 0 < n) :
    inverseOrbit (f ^ n) z = inverseOrbit f z := by
  ext x
  simp only [inverseOrbit, Set.mem_ofPred_eq, comap_pow, ← iterate_mul]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨n * k, hk⟩
  · rintro ⟨k, hk⟩
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' (Nat.le_mul_of_pos_left k hn)
    refine ⟨k, ?_⟩
    rw [hd, iterate_add_apply, hk]
    exact (show IsFixedPt (comap f) z from hfix).iterate d

theorem inverseOrbit_density [IsDomain (Localization.AtPrime z.asIdeal)]
    (hf : f.Finite) (hinj : Injective f) (hfix : comap f z = z) (he : EtaleAt f z)
    (hQ : 1 < Q) (hdeg : ∀ n : ℕ, 0 < n → DegreeFormula (f ^ n) z (Q ^ n)) :
    (vanishingIdeal (inverseOrbit f z)).map (algebraMap R (Localization.AtPrime z.asIdeal)) = ⊥ :=
  map_vanishingIdeal_eq_bot hf hinj (inverseOrbit_invariant hfix)
    (subset_closure ⟨0, rfl⟩) hfix he hQ hdeg

end Density

end TorsionFields.Rigidity.InverseSpectrum
