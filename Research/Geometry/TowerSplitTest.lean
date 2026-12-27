import Research.Geometry.SplitChartUnramified
import Research.Geometry.SplitChartExistence
import Research.Geometry.ChartTangent
import Research.Geometry.TowerInjectiveJets

/-! Tower convergence using only the smooth disk at a split section. -/
noncomputable section
namespace TorsionFields.Geometry
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter NumberField IsLocalRing
open ReturnComparison Disk Rigidity.InverseSpectrum
open scoped Topology

namespace Disk
open KaehlerDifferential

/-- For smooth local algebras of the same relative dimension, an unramified
map is étale at the indicated prime. Localizing only the target is essential:
the two different scalar actions remain separate. -/
theorem isEtaleAt_of_isUnramifiedAt_of_rank (O : Type*) {A B : Type*}
    [CommRing O] [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
    [Algebra O A] [Algebra O B]
    [Algebra.EssFiniteType O A] [Algebra.EssFiniteType O B]
    [Algebra.FormallySmooth O A] [Algebra.FormallySmooth O B]
    (f : A →+* B) (hf : ∀ a, f (algebraMap O A a) = algebraMap O B a)
    (q : PrimeSpectrum B)
    (hu : (Localization.localRingHom (q.asIdeal.comap f) q.asIdeal f rfl).FormallyUnramified)
    (hr : Module.finrank A Ω[A⁄O] = Module.finrank B Ω[B⁄O]) : EtaleAt f q := by
  let := f.toAlgebra
  have : IsScalarTower O A B := .of_algebraMap_eq fun a => (hf a).symm
  have : Algebra.IsUnramifiedAt A q.asIdeal := (localRingHom_formallyUnramified_iff f _).mp hu
  let C := Localization.AtPrime q.asIdeal
  have : IsScalarTower O A C := .to₁₂₄ O A B C
  have : Algebra.FormallyEtale B C := .of_isLocalization q.asIdeal.primeCompl
  have : Algebra.FormallySmooth O C := .comp O B C
  have : Module.Free A Ω[A⁄O] := Module.free_of_flat_of_isLocalRing
  have : Module.Free B Ω[B⁄O] := Module.free_of_flat_of_isLocalRing
  let e := tensorKaehlerEquivOfFormallyEtale O B C
  have : Module.Free C Ω[C⁄O] := Module.Free.of_equiv e
  have : Module.Finite C Ω[C⁄O] := Module.Finite.equiv e
  apply formallyEtale_of_bijective_differentials O A C
  apply OrzechProperty.bijective_of_surjective_of_finrank_le
  · intro x
    exact (exact_mapBaseChange_map O A C x).mp (Subsingleton.elim _ _)
  · rw [← e.finrank_eq, Module.finrank_baseChange, Module.finrank_baseChange, hr]

/-- A nonempty étale open in the source forces injectivity over a domain. -/
private theorem injective_of_etaleAt {A B : Type*} [CommRing A] [CommRing B]
    [IsDomain A] [IsDomain B] [IsNoetherianRing A] {f : A →+* B} {q : PrimeSpectrum B}
    (hf : f.Finite) (he : EtaleAt f q) : Function.Injective f := by
  let := f.toAlgebra
  have : Algebra.FiniteType A B := hf.finiteType
  have : Algebra.FinitePresentation A B := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : Algebra.IsEtaleAt A q.asIdeal := he
  obtain ⟨r, hr, h⟩ := Algebra.exists_etale_of_isEtaleAt (R := A) q.asIdeal
  have hr0 : r ≠ 0 := by rintro rfl; exact hr q.asIdeal.zero_mem
  have := IsLocalization.Away.isDomain (Localization.Away r) hr0
  intro x y hxy
  apply FaithfulSMul.algebraMap_injective A (Localization.Away r)
  rw [IsScalarTower.algebraMap_eq A B (Localization.Away r)]
  exact congrArg (algebraMap B (Localization.Away r)) hxy

variable {O R : Type} [CommRing O] [IsLocalRing O] [IsPrecomplete (maximalIdeal O) O]
  [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Algebra O R]
local notation "R̂" => AdicCompletion (maximalIdeal R) R
local notation "j" => algebraMap R R̂

/-- In a domain chart the density argument needs no dominance or reducedness
away from the center, nor a second completion at the generic section. -/
theorem inverse_jets_of_disk_domain [IsDomain R̂] [Finite (ResidueField R)]
    {f : R →+* R} [IsLocalHom f] {z : PrimeSpectrum R} [hfin : Module.Finite O (R ⧸ z.asIdeal)]
    {π : R} {Q : ℕ} (hf : f.Finite) (hπ : π ∈ maximalIdeal R) (hfix : f π = π)
    (hQ : 1 < Q) (hF : ∀ a, f a - a ^ Q ∈ Ideal.span {π})
    (hz : π ∉ z.asIdeal) (hsection : PrimeSpectrum.comap f z = z) (he : EtaleAt f z)
    {I : Type*} {l : Filter I} {u : I → R →+* R}
    (h : ∀ P ∈ inverseOrbit f z, ∀ᶠ i in l, ∀ a, u i a - a ∈ P.asIdeal) :
    JetsTendstoId z l u := by
  have := isNoetherianRing_adicCompletion (maximalIdeal R)
  have : Finite (ResidueField R̂) :=
    Finite.of_surjective _ (AdicCompletion.residueField_map_bijective R).surjective
  have hp := comap_completedPrime z hfin
  have hv := map_etaleAt hf hp he
  have hπ' : j π ∈ maximalIdeal R̂ := map_maximalIdeal_le j (Ideal.mem_map_of_mem _ hπ)
  have hz' : j π ∉ (completedPrime z hfin).asIdeal := by
    rw [← Ideal.mem_comap, ← PrimeSpectrum.comap_asIdeal, hp]
    exact hz
  have hd := frobenius_inverse_density (map_finite hf) (injective_of_etaleAt (map_finite hf) hv)
    hπ' (map_fix hfix) hQ (map_frobenius hF) hz' (comap_map_fixed O hp hsection) hv
  refine jetsTendstoId_of_completed_density
    (fun n => (genericJetIdeal_completedAtPrime O z _ (congrArg PrimeSpectrum.asIdeal hp.symm) n).le)
    hd fun P hP a => ?_
  exact (h _ (comap_mem_inverseOrbit hp hP)).mono fun _ hi => hi a

end Disk

namespace Model.SplitChart
variable {K D : Type} [Field K] [NumberField K] [Field D] [Algebra K D]
  {Y : Model K} {P : Y.Pt D} {p : ℕ} [Fact p.Prime] {ι : D →+* ℚ_[p]} {v : Place K}
  {J : Type} [Fintype J] (C : Y.SplitChart P ι v J) {U : Y.X.Opens} [Smooth (U.ι ≫ Y.π)]

/-- Étaleness on the section prime of the uncompleted germ ring. -/
theorem etaleAt_section (he : Y.GenericEtaleOn U) (hU : C.projection C.y ∈ U) :
    EtaleAt (loop C.lift C.y (C.closed_fixed C.prime)) (sectionPrime C.z C.y rfl) := by
  let := (stalkBase C.π C.y).toAlgebra
  obtain ⟨hft, hs⟩ := stalkBase_essFiniteType_formallySmooth (formallySmooth_snd_of_mem U hU)
  have : Algebra.EssFiniteType ℤ_[p] C.Germ := hft
  have : Algebra.FormallySmooth ℤ_[p] C.Germ := hs
  have hx : C.source.fromSpecStalk C.y (sectionPrime C.z C.y rfl) =
      C.z (⊥ : PrimeSpectrum ℤ_[p]) :=
    congrArg (fun f : Spec (.of ℤ_[p]) ⟶ C.source => f (⊥ : PrimeSpectrum ℤ_[p]))
      (sp_sectionEval (z := C.z) rfl)
  have h := loop_formallyUnramified (C.closed_fixed C.prime) (sectionPrime C.z C.y rfl) (by
    rw [hx]
    exact C.generic_section_stalkMap he (C.specializes.mem_open U.isOpen hU) C.prime)
  exact isEtaleAt_of_isUnramifiedAt_of_rank ℤ_[p] (loop C.lift C.y (C.closed_fixed C.prime))
    (loop_stalkBase C.red.over _) (sectionPrime C.z C.y rfl) h rfl

variable [NumberField D] [Algebra K ℂ] [IsProper Y.π] (i : D →ₐ[K] ℂ)

/-- A finite list from the inverse tower controls each prescribed jet in the disk. -/
theorem jets_towerFilter (he : Y.GenericEtaleOn U) (hU : C.projection C.y ∈ U) :
    JetsTendstoId (sectionPrime C.z C.y rfl) (Y.towerFilter (Y.change i P) v (Y.returnSubmonoid P))
      (fun b => loop (Y.baseEnd C.g b.val) C.y (C.closed_fixed b)) := by
  have := LocallyOfFiniteType.isLocallyNoetherian C.π
  have : IsFinite C.lift := Y.isFinite_baseEnd_of_specializes v C.g fun s => by
    rw [← C.center]
    exact (specializes_closedPoint s).map C.g.continuous
  let := (stalkBase C.π C.y).toAlgebra
  have : IsDomain (AdicCompletion (maximalIdeal C.Germ) C.Germ) := by
    have := NoZeroDivisors.to_isDomain (MvPowerSeries J ℤ_[p])
    exact C.chart.ringEquiv.injective.isDomain C.chart.ringEquiv
  have := finite_stalk_residue (z := C.z) rfl
  have := sectionPrime_finite (π := C.π) (y := C.y) rfl C.section_eq rfl
  have hp : (p : ℤ_[p]) ∈ (C.π C.y).asIdeal := by
    have hb : C.π C.y = closedPoint ℤ_[p] :=
      congrArg (fun f : Spec (.of ℤ_[p]) ⟶ Spec (.of ℤ_[p]) => f (closedPoint ℤ_[p])) C.section_eq
    rw [hb]
    change (p : ℤ_[p]) ∈ maximalIdeal ℤ_[p]
    rw [PadicInt.maximalIdeal_eq_span_p]
    exact Ideal.mem_span_singleton_self _
  obtain ⟨_, _, hπ, hfix, hF⟩ := C.red.special hp
  have hp0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  refine inverse_jets_of_disk_domain (O := ℤ_[p])
    (loop_finite C.lift C.y (C.closed_fixed C.prime) C.preimage_center) hπ (hfix _)
    (Fact.out : p.Prime).one_lt hF (notMem_sectionPrime C.section_eq rfl hp0)
    (sectionPrime_fixed (C.section_fixed C.prime) rfl _) (C.etaleAt_section he hU)
    (eventually_loop_of_fixing_inverse ℚ_[p] C.section_eq rfl C.red.over
      (C.closed_fixed C.prime) C.closed_fixed ?_)
  intro F _ t Q _ n hn
  have hfix' : C.z ≫ Y.baseEnd C.g (primeId v ^ 1) = C.z := by
    rw [pow_one]
    exact C.section_fixed C.prime
  apply eventually_fix_inverse_of_tower i C.generic_eq one_pos hfix' t Q n
  rw [pow_one]
  exact hn

/-- The convergence field of a tower test, in any chosen tangent basis. -/
theorem tendsto_tangentMatrix_towerFilter (he : Y.GenericEtaleOn U) (hU : C.projection C.y ∈ U)
    {n : Type} [Fintype n] [DecidableEq n] (B : Module.Basis n D (Y.TangentSpace P)) :
    Tendsto (fun b => (Y.tangentMatrix P B b).map ι)
      (Y.towerFilter (Y.change i P) v (Y.returnSubmonoid P)) (𝓝 1) :=
  tendsto_tangentMatrix_of_jets ι B C.section_eq C.generic_eq rfl C.closed_fixed
    (C.jets_towerFilter i he hU)

variable [DecidableEq J]

include i in
/-- With the disk fixed, almost every prime admits a positive return power
whose Jacobian is invertible over this disk's integer ring. -/
theorem eventually_isUnit_jacobian_prime_pow (he : Y.GenericEtaleOn U)
    (hU : C.projection C.y ∈ U) :
    ∀ᶠ w in cofinite, ∃ n : ℕ, 0 < n ∧ ∃ hn : Y.act (primeId w ^ n) P = P,
      IsUnit (Rigidity.Chart.jacobian (C.series ⟨primeId w ^ n, hn⟩)) :=
  C.eventually_isUnit_jacobian_of_jets i (C.jets_towerFilter i he hU)

theorem eventually_injOn_tower (he : Y.GenericEtaleOn U) (hU : C.projection C.y ∈ U) :
    ∀ᶠ w in cofinite, ∃ e : ℕ, 0 < e ∧ Y.act (primeId w ^ e) (Y.change i P) = Y.change i P ∧
      Set.InjOn (Y.act (primeId w ^ e)) (Y.tower (Y.change i P) v) :=
  C.eventually_injOn_tower_of_jets i (C.jets_towerFilter i he hU)

/-- The modulus and the matrix convergence can be taken from the same split chart. -/
theorem exists_tower_modulus (he : Y.GenericEtaleOn U) (hU : C.projection C.y ∈ U)
    (a : Y.returnSubmonoid P) (ha : IsUnit (Rigidity.Chart.jacobian (C.series a)))
    (hp : ∀ w : Place K, (p : 𝓞 K) ∈ w.asIdeal → ¬ a.val.val ≤ w.asIdeal) :
    ∃ m : Hilbert12.Modulus K, m.realPlaces = Finset.univ ∧ m.finite ≤ Ideal.span {(p : 𝓞 K)} ∧
      a.val.val ∈ Hilbert12.PrimeTo m ∧ Y.UnramifiedTower (Y.change i P) v m ∧
      ContainsRay (Y.returnSubmonoid P) m :=
  Y.exists_tower_modulus_of_change (i := i) (Z := P) rfl
    (by rw [← Y.change_act, C.fixed]) (C.eventually_injOn_tower i he hU) a
    (C.injOn_tower_of_isUnit_jacobian i ha) hp

end Model.SplitChart

#print axioms Disk.isEtaleAt_of_isUnramifiedAt_of_rank
#print axioms Disk.inverse_jets_of_disk_domain
#print axioms Model.SplitChart.etaleAt_section
#print axioms Model.SplitChart.jets_towerFilter
#print axioms Model.SplitChart.tendsto_tangentMatrix_towerFilter
#print axioms Model.SplitChart.eventually_isUnit_jacobian_prime_pow
#print axioms Model.SplitChart.eventually_injOn_tower
#print axioms Model.SplitChart.exists_tower_modulus
end TorsionFields.Geometry
