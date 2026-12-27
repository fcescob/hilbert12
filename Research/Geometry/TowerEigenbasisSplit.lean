import Research.Geometry.TowerSplitTest
import Research.Geometry.SplitChartUnramifiedUnit
import Research.Geometry.TowerSemisimple

/-! Simultaneous choice of a split chart, inverse tower and signed ray level. -/
noncomputable section
namespace TorsionFields.Geometry.Model
open AlgebraicGeometry CategoryTheory NumberField IsLocalRing Filter Hilbert12
open SplitPlaceTransport Disk
open scoped Topology

variable {K D : Type} [Field K] [NumberField K] [Field D] [Algebra K D]
  {Y : Model K} {Z : Y.Pt D} {U : Y.X.Opens}

/-- A tangent killed by a return is a residue-field derivation annihilating the
image of the unramified stalk map. No choice of split prime is needed here. -/
theorem GenericEtaleOn.tangentAction_isUnit (he : Y.GenericEtaleOn U)
    (hU : Y.tangentPoint Z ∈ U) (a : Y.returnSubmonoid Z) : IsUnit (Y.tangentAction Z a) := by
  let A := Y.X.presheaf.stalk (Y.tangentPoint Z)
  let f := loop (Y.ψ a.val) (Y.tangentPoint Z) (Y.return_point Z a)
  have hf : (Localization.localRingHom ((maximalIdeal A).comap f) (maximalIdeal A)
      f rfl).FormallyUnramified := by
    apply loop_formallyUnramified (Y.return_point Z a) (closedPoint A)
    rw [Scheme.fromSpecStalk_closedPoint]
    exact he.return_stalkMap hU a
  let : Algebra A D := (Y.tangentEval Z).toAlgebra
  have hk : RingHom.ker (algebraMap A D) = maximalIdeal A := by
    change RingHom.ker (Y.tangentEval Z) = _
    rw [RingHom.ker_eq_comap_bot, ← maximalIdeal_eq_bot, maximalIdeal_comap]
  rw [LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  apply Subtype.ext
  funext r
  exact FormalUnramified.residue_derivation_eq_zero f _ hf hk x.val x.property.1 x.property.2.1
    (fun t => congrFun (congrArg Subtype.val hx) t) r

private theorem avoids_large_prime (a : Id K) {p : ℕ} (hp : p.Prime)
    (h : Ideal.absNorm a.val < p) (w : Place K) (hw : (p : 𝓞 K) ∈ w.asIdeal) :
    ¬ a.val ≤ w.asIdeal := by
  intro ha
  have hc := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt
    (Ideal.absNorm_pos_of_nonZeroDivisors a) h)).isCoprime.map (Int.castRingHom (𝓞 K))
  rw [map_natCast, map_natCast] at hc
  obtain ⟨x, y, hxy⟩ := hc
  apply w.isPrime.one_notMem
  rw [← hxy]
  exact w.asIdeal.add_mem (w.asIdeal.mul_mem_left x hw) (w.asIdeal.mul_mem_left y (ha a.val.absNorm_mem))

variable [NumberField D] [Algebra K ℂ] [IsProper Y.π] [Smooth (U.ι ≫ Y.π)]
  {n : Type} [Fintype n] [DecidableEq n]

/-- Choose the prime after the coefficient overfield and the single operator
have been prescribed. Both the chart and the unit criterion hold uniformly
for every embedding above this rational prime. -/
theorem GenericEtaleOn.exists_split_tower_data_over (he : Y.GenericEtaleOn U)
    (i : D →ₐ[K] ℂ) (ho : Y.FiniteOrbit (Y.change i Z)) (hU : Y.tangentPoint Z ∈ U)
    (B : Module.Basis n D (Y.TangentSpace Z)) (a : Y.returnSubmonoid Z)
    {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (e : D →+* L) :
    ∃ (p : ℕ) (_hp : Fact p.Prime), 2 < p ∧ ∃ (ι : L →+* ℚ_[p]) (v : Place K) (m : Modulus K),
      m.realPlaces = Finset.univ ∧ m.finite ≤ Ideal.span {(p : 𝓞 K)} ∧ a.val.val ∈ PrimeTo m ∧
      Y.UnramifiedTower (Y.change i Z) v m ∧ ContainsRay (Y.returnSubmonoid Z) m ∧
      Tendsto (fun b => (Y.tangentMatrix Z B b).map (ι.comp e))
        (Y.towerFilter (Y.change i Z) v (Y.returnSubmonoid Z)) (𝓝 1) := by
  have hZ := (Y.finite_orbit_change i Z).mp ho
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((Y.eventually_exists_splitChart Z hZ U hU).and ((he.eventually_jacobian_isUnit hU a).and
      ((eventually_gt_atTop 2).and (eventually_gt_atTop (Ideal.absNorm a.val.val)))))
  obtain ⟨q, hq, hs, ⟨W⟩, -⟩ := SplitValuations.exists_split (K := K) (D := L)
    (Finset.range N) ∅ ∅
  obtain ⟨hchart, hunit, hodd, hnorm⟩ := hN q.val (Nat.not_lt.mp (mt Finset.mem_range.mpr hq))
  let ι := embedding hs W.property
  obtain ⟨r, C, hC⟩ := hchart (ι.comp e)
  obtain ⟨m, hm, hl, ha, hu, hc⟩ := C.exists_tower_modulus i he hC a
    (hunit _ _ _ C) (avoids_large_prime a.val q.property hnorm)
  exact ⟨q.val, inferInstance, hodd, ι, _, m, hm, hl, ha, hu, hc,
    C.tendsto_tangentMatrix_towerFilter i he hC B⟩

/-- With Galois coefficient field, the convergence and modulus data use that
very field, so any prescribed labeling of the embeddings can be retained. -/
theorem GenericEtaleOn.exists_split_tower_data [IsGalois ℚ D] (he : Y.GenericEtaleOn U)
    (i : D →ₐ[K] ℂ) (ho : Y.FiniteOrbit (Y.change i Z)) (hU : Y.tangentPoint Z ∈ U)
    (B : Module.Basis n D (Y.TangentSpace Z)) (a : Y.returnSubmonoid Z) :
    ∃ (p : ℕ) (_hp : Fact p.Prime), 2 < p ∧ ∃ (ι : D →+* ℚ_[p]) (v : Place K) (m : Modulus K),
      m.realPlaces = Finset.univ ∧ m.finite ≤ Ideal.span {(p : 𝓞 K)} ∧ a.val.val ∈ PrimeTo m ∧
      Y.UnramifiedTower (Y.change i Z) v m ∧ ContainsRay (Y.returnSubmonoid Z) m ∧
      Tendsto (fun b => (Y.tangentMatrix Z B b).map ι)
        (Y.towerFilter (Y.change i Z) v (Y.returnSubmonoid Z)) (𝓝 1) :=
  he.exists_split_tower_data_over i ho hU B a (RingHom.id D)

/-- Package the split test with a specified coefficient embedding and a
specified injection of all base-field embeddings. -/
theorem GenericEtaleOn.nonempty_towerTest_of_galois (he : Y.GenericEtaleOn U)
    (i : D →ₐ[K] ℂ) (ho : Y.FiniteOrbit (Y.change i Z)) (hU : Y.tangentPoint Z ∈ U)
    (B : Module.Basis n D (Y.TangentSpace Z)) (a : Y.returnSubmonoid Z)
    {E L : Type} [Field E] [Algebra D E] [Field L] [NumberField L] [IsGalois ℚ L]
    (e : E →+* L) (j : Emb K → K →ₐ[ℚ] L) (hj : Function.Injective j) :
    Nonempty (Y.TowerTest (Y.change i Z) (Y.tangentMatrix Z B) E a) := by
  obtain ⟨p, hp, hodd, ι, v, m, hm, hl, ha, hu, hc, ht⟩ :=
    he.exists_split_tower_data_over i ho hU B a (e.comp (algebraMap D E))
  exact ⟨⟨L, e, p, hodd, ι, j, hj, m, hl, hm, hc, ha, v, hu, ht⟩⟩

#print axioms GenericEtaleOn.tangentAction_isUnit
#print axioms GenericEtaleOn.exists_split_tower_data_over
#print axioms GenericEtaleOn.exists_split_tower_data
#print axioms GenericEtaleOn.nonempty_towerTest_of_galois
end TorsionFields.Geometry.Model
