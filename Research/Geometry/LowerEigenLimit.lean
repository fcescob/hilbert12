import Research.Geometry.LowerEigenLimitBase
import Research.Geometry.LowerEigenLimitSmooth
import Research.Geometry.ReducedBaseEnd
import Research.Geometry.JetRestrictionBase

/-! Convergence of tangent eigencharacters at every place supporting a return.
The section need only meet the smooth open on the generic fibre. -/
noncomputable section
namespace TorsionFields.Geometry.Model
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter NumberField IsLocalRing
open ReturnComparison Disk Rigidity.InverseSpectrum VerticalBranch
open scoped Topology

variable {K : Type} [Field K] [NumberField K] {Y : Model K} {U : Y.X.Opens}
  [Smooth (U.ι ≫ Y.π)]

section Generic
variable {O F : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Field F] [Algebra K F] [Algebra O F] [IsFractionRing O F]
  {Z : Y.Pt F} {g : Spec (.of O) ⟶ Base K} {z : Spec (.of O) ⟶ pullback Y.π g}
  (hg : sp (algebraMap O F) ≫ g = genericMap K F)
  (hz : z ≫ pullback.snd Y.π g = 𝟙 _)
  (hZ : sp (algebraMap O F) ≫ z ≫ pullback.fst Y.π g = Z.val)
  (hU : Y.tangentPoint Z ∈ U)
local notation "y" => (z (closedPoint O))
local notation "q" => (sectionPrime z y rfl)
local notation "A" => (Localization.AtPrime (PrimeSpectrum.asIdeal q))

include hg hz hZ hU

theorem completed_domain_sectionPrime : IsDomain (AdicCompletion (maximalIdeal A) A) :=
  completed_domain_of_local_equiv (Y.jetRestrictionEquiv hg hz hZ)
    (geometricPoint_completed_domain hU)

theorem etaleAt_sectionPrime (he : Y.GenericEtaleOn U) {a : Id K} (ha : Y.act a Z = Z)
    (hza : z ≫ Y.baseEnd g a = z) :
    EtaleAt (loop (Y.baseEnd g a) y (fixed_reduction hza rfl)) q :=
  etaleAt_of_local_equiv q _ (congrArg PrimeSpectrum.asIdeal
    (sectionPrime_fixed hza rfl (fixed_reduction hza rfl)).symm)
    (Y.jetRestrictionEquiv hg hz hZ) _
    (he.geometricLoop hU ha (by rw [← Y.geometricPoint_act, ha]))
    (Y.jetRestrictionEquiv_loop hg hz hZ a hza ha)

end Generic

namespace Vector
variable [IsProper Y.π] [IsReduced Y.X] [Algebra K ℂ] {D : Type} [Field D] [NumberField D]
  [Algebra K D] {P : Y.Pt D} (V : Y.Vector P) {χ : IdealCharacter K D}
  {v : Place K} {u : IdeleGroup K}

/-- The diagonal lower-field limit for an actual eigenvector. The target
place may be ramified, and no smoothness of the special fibre is required. -/
theorem tendsto_eigen_of_returns (hsurj : ∀ a, Function.Surjective (Y.geometricEnd K a))
    (he : Y.GenericEtaleOn U) (hP : Y.tangentPoint P ∈ U) (i : D →ₐ[K] ℂ)
    (w : Place D) (hw : w.asIdeal.LiesOver v.asIdeal) (hret : Y.Returns (Y.change i P) v)
    (hn : V.Nonzero) (hχ : V.Eigen χ) (M : MovingIdeals u) (hfix : Fixes (recK K u) Y.finiteField)
    (ha : ∀ᶠ n in atTop, M.a n ∈ χ.domain) :
    Tendsto (fun n => algebraMap D (w.adicCompletion D) (χ.value (M.a n)).val) atTop (𝓝 1) := by
  let g := completionBase (K := K) w
  let Z := Y.change (completionEmbedding w) P
  have hU : Y.tangentPoint Z ∈ U := by rwa [show Y.tangentPoint Z = Y.tangentPoint P from
    Y.tangentPoint_change P (completionEmbedding w)]
  have hg := completionBase_generic (K := K) w
  obtain ⟨z, hz, hZ, hzret⟩ := Y.exists_completion_section P w
  obtain ⟨r, hr, hdiv, har⟩ := Y.exists_completion_return P w ((Y.returns_change i P v).mp hret)
  have hzf := hzret _ har
  have := Y.pullback_reduced_of_genericMap g (w.adicCompletion D) hg
  have := Y.baseEnd_surjective_of_geometricEnd g (hsurj (primeId v ^ r))
  exact V.tendsto_eigen_on_pullback w (algebraMap D (w.adicCompletion D)) hn hχ M hfix ha
    (completionBase_center w hw) (completionBase_card w hw) hdiv hr hz hzf hZ rfl
    (etaleAt_sectionPrime hg hz hZ hU he har hzf) (completed_domain_sectionPrime hg hz hZ hU)

end Vector

#print axioms completed_domain_sectionPrime
#print axioms etaleAt_sectionPrime
#print axioms Vector.tendsto_eigen_of_returns
end TorsionFields.Geometry.Model
