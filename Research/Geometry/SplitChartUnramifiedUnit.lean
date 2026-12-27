import Research.Geometry.SplitChartUnramified
import Research.Geometry.SplitChartExistencePlaces

/-! At all but finitely many places a fixed generic étale return has unit Jacobian. -/
noncomputable section
namespace TorsionFields.Geometry.Model
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing NumberField Filter
open ReturnComparison Disk Rigidity.Chart ChartTangent SplitPlaceTransport
open scoped Matrix

variable {K D : Type} [Field K] [NumberField K] [Field D] [Algebra K D]
  {Y : Model K} {P : Y.Pt D} {U : Y.X.Opens}

namespace SplitChart
variable {p : ℕ} [Fact p.Prime] {ι : D →+* ℚ_[p]} {v : Place K} {J : Type} [Fintype J]
  (C : Y.SplitChart P ι v J)

/-- The structural morphism underlying *any* split extension is determined by
its generic section, independently of how the chart was constructed. -/
theorem section_over :
    (C.z ≫ C.projection) ≫ Y.π = sp (integerMap (ι.comp (algebraMap K D))) := by
  have he : sp (algebraMap ℤ_[p] ℚ_[p]) ≫ ((C.z ≫ C.projection) ≫ Y.π) =
      sp ι ≫ genericMap K D := by
    rw [← Category.assoc, show sp (algebraMap ℤ_[p] ℚ_[p]) ≫ C.z ≫ C.projection =
      sp ι ≫ P.val from C.generic_eq, Category.assoc, P.property]
  obtain ⟨f, hf⟩ := Spec.map_surjective ((C.z ≫ C.projection) ≫ Y.π)
  rw [← hf]
  change sp f.hom = _
  apply congrArg sp
  apply (RingHom.cancel_left (IsFractionRing.injective ℤ_[p] ℚ_[p])).mp
  apply sp_inj
  rw [sp_comp, show sp f.hom = _ from hf, he, sp_comp]
  rw [genericMap, ← Spec.map_comp, ← Spec.map_comp]
  rfl

/-- Use first jets on actual germs. A tangent in the kernel of the reduced
Jacobian would give a derivation killing the stalk pullback. This argument
needs neither a singleton fiber nor a finite endomorphism. -/
theorem jacobian_isUnit_of_stalkMap [DecidableEq J] (a : Y.returnSubmonoid P)
    (h : ((Y.baseEnd C.g a.val).stalkMap C.y).hom.FormallyUnramified) :
    IsUnit (jacobian (C.series a)) := by
  let k := ResidueField ℤ_[p]
  let ρ := residue ℤ_[p]
  let e := (ρ.comp MvPowerSeries.constantCoeff).comp C.taylor
  let : Algebra C.Germ k := e.toAlgebra
  have hk : RingHom.ker (algebraMap C.Germ k) = maximalIdeal C.Germ := by
    ext r
    rw [RingHom.mem_ker]
    change residue ℤ_[p] (MvPowerSeries.constantCoeff (C.taylor r)) = 0 ↔ _
    rw [C.taylor_constant, residue_eq_zero_iff, ← Ideal.mem_comap, maximalIdeal_comap]
  let f := loop (Y.baseEnd C.g a.val) C.y (C.closed_fixed a)
  have hf : (Localization.localRingHom ((maximalIdeal C.Germ).comap f) (maximalIdeal C.Germ)
      f rfl).FormallyUnramified := by
    apply loop_formallyUnramified (C.closed_fixed a) (closedPoint C.Germ)
    rw [Scheme.fromSpecStalk_closedPoint]
    exact h
  rw [Matrix.isUnit_iff_isUnit_det, ← residue_ne_zero_iff_isUnit, RingHom.map_det,
    RingHom.mapMatrix_apply]
  intro hdet
  obtain ⟨x, hx, hMx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let δ := firstJet ρ x
  let d (r : C.Germ) := δ.val (C.taylor r)
  have hd : ∀ r, d r = 0 := by
    refine FormalUnramified.residue_derivation_eq_zero f _ hf hk d ?_ ?_ ?_
    · intro r s
      unfold d
      rw [map_add]
      exact δ.property.1 _ _
    · intro r s
      unfold d
      rw [map_mul]
      exact δ.property.2.1 _ _
    · intro r
      change (jet ρ x (C.taylor (loop _ _ (C.closed_fixed a) r))).snd = 0
      rw [C.taylor_loop, jet_subst ρ (C.constant a), hMx, jet_snd, map_zero]
  obtain ⟨r, hr⟩ := C.exists_unimodular_germs
  have hu : IsUnit ((jacobian fun i => C.taylor (r i)).map ρ) := hr.map ρ.mapMatrix
  apply hx
  apply Matrix.mulVec_injective_of_isUnit hu
  rw [Matrix.mulVec_zero]
  exact funext fun i => hd (r i)

end SplitChart

variable [NumberField D]

/-- One bound for the unramified locus of a fixed return, for all embeddings
and all choices of split chart. The open is on the original integral model. -/
theorem eventually_split_stalkMap (a : Y.returnSubmonoid P)
    (ha : ((Y.ψ a.val).stalkMap (Y.tangentPoint P)).hom.FormallyUnramified) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (ι : D →+* ℚ_[p]) (v : Place K)
      (J : Type) [Fintype J] (C : Y.SplitChart P ι v J),
      ((Y.baseEnd C.g a.val).stalkMap C.y).hom.FormallyUnramified := by
  have : LocallyOfFiniteType (Y.ψ a.val ≫ Y.π) := by rw [Y.over]; infer_instance
  have := locallyOfFiniteType_of_comp (Y.ψ a.val) Y.π
  let V : Y.X.Opens := ⟨_, VerticalBranch.isOpen_formallyUnramified (Y.ψ a.val)⟩
  filter_upwards [Y.eventually_split_reduction_mem P V ha] with p hp _ ι v J _ C
  exact C.baseEnd_stalkMap _ _ (hp ι (C.z ≫ C.projection) C.generic_eq C.section_over)

theorem GenericEtaleOn.eventually_jacobian_isUnit (he : Y.GenericEtaleOn U)
    (hP : Y.tangentPoint P ∈ U) (a : Y.returnSubmonoid P) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (ι : D →+* ℚ_[p]) (v : Place K)
      (J : Type) [Fintype J] [DecidableEq J] (C : Y.SplitChart P ι v J),
      IsUnit (jacobian (C.series a)) := by
  filter_upwards [eventually_split_stalkMap a (he.return_stalkMap hP a)] with p hp _ ι v J _ _ C
  exact C.jacobian_isUnit_of_stalkMap a (hp ι v J C)

theorem GenericEtaleOn.cofinite_jacobian_isUnit (he : Y.GenericEtaleOn U)
    (hP : Y.tangentPoint P ∈ U) (a : Y.returnSubmonoid P) :
    ∀ᶠ v : Place K in cofinite, ∀ (p : ℕ) [Fact p.Prime] (ι : D →+* ℚ_[p])
      (J : Type) [Fintype J] [DecidableEq J] (C : Y.SplitChart P ι v J),
      IsUnit (jacobian (C.series a)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (he.eventually_jacobian_isUnit hP a)
  have hb : ∀ᶠ v : Place K in cofinite, N < norm v := by
    rw [eventually_cofinite]
    simpa only [Set.compl_ofPred, not_lt, norm, Ideal.absNorm_apply, Submodule.cardQuot_apply]
      using Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le (S := 𝓞 K) N
  filter_upwards [hb] with v hv p _ ι J _ _ C
  exact hN p (C.norm_eq ▸ hv.le) ι v J C

#print axioms SplitChart.section_over
#print axioms SplitChart.jacobian_isUnit_of_stalkMap
#print axioms eventually_split_stalkMap
#print axioms GenericEtaleOn.eventually_jacobian_isUnit
#print axioms GenericEtaleOn.cofinite_jacobian_isUnit
end TorsionFields.Geometry.Model
