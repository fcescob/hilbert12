import Research.Geometry.JetFrameTangent
import Mathlib.RingTheory.MvPowerSeries.Rename

/-! Simultaneous alignment of all generic return jets with a prescribed
basis of the geometric tangent space. No properness, integral model of the
basis, or smoothness at a special reduction is required. -/
noncomputable section
namespace TorsionFields.Geometry.Model
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
open Disk MvPowerSeries Rigidity.Chart
open scoped Classical Matrix

variable {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F]
  (Y : Model K) (Z : Y.Pt F)

local notation "π₀" => pullback.snd Y.π (genericMap K F)
local notation "x₀" => Y.geometricPoint Z
local notation "ε₀" => sectionEval (Y.geometricSection Z) x₀ rfl

/-- Smoothness near the original point suffices after arbitrary scalar extension. -/
lemma formallySmooth_geometricPoint (U : Y.X.Opens) [Smooth (U.ι ≫ Y.π)]
    (hU : Y.tangentPoint Z ∈ U) : ((π₀).stalkMap x₀).hom.FormallySmooth := by
  have hy : pullback.fst Y.π (genericMap K F) x₀ ∈ U := (Y.jetPoint_fst Z).symm ▸ hU
  obtain ⟨x, hx⟩ := U.range_ι.ge hy
  obtain ⟨z, _, hz⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := U.ι) (g := pullback.fst Y.π (genericMap K F)) x x₀ hx
  have : Smooth (pullback.snd U.ι (pullback.fst Y.π (genericMap K F)) ≫ π₀) := by
    rw [← pullbackRightPullbackFstIso_hom_snd]
    infer_instance
  rw [← Scheme.Hom.mem_smoothLocus, ← hz, ← Scheme.Hom.mem_preimage,
    Scheme.Hom.preimage_smoothLocus_eq, Scheme.Hom.smoothLocus_eq_top]
  exact Set.mem_univ _

variable {I J : Type} [Fintype I] [Fintype J]

private def renameJet (C : Y.JetChart Z I) (e : I ≃ J) : Y.JetChart Z J := by
  let := (stalkBase π₀ x₀).toAlgebra
  exact C.trans (renameEquiv F e)

/-- Smooth parameters indexed by the given basis set, before linear alignment. -/
theorem exists_jetParameters (U : Y.X.Opens) [Smooth (U.ι ≫ Y.π)] (hU : Y.tangentPoint Z ∈ U)
    (B : Module.Basis J F (Y.TangentSpace Z)) :
    ∃ (C : Y.JetChart Z J) (r : J → Y.JetGerm Z),
      RingHom.ker ε₀ = Ideal.span (Set.range r) ∧
      ∀ j, Y.jetTaylor Z C (r j) = MvPowerSeries.X j := by
  have := LocallyOfFiniteType.isLocallyNoetherian π₀
  obtain ⟨r, C, hr, hx⟩ := exists_smoothAt_chart (Y.jetSection_base Z) (y := x₀) rfl
    (Y.formallySmooth_geometricPoint Z U hU)
  have he := (Y.jetVelocityEquiv Z C r hr hx).finrank_eq.trans (Module.finrank_eq_card_basis B)
  rw [Module.finrank_pi] at he
  let e := Fintype.equivOfCardEq he
  refine ⟨Y.renameJet Z C e, r ∘ e.symm, by rw [e.symm.surjective.range_comp, hr], ?_⟩
  intro j
  change rename e (C.ringEquiv (algebraMap (Y.JetGerm Z) _ (r (e.symm j)))) = _
  rw [hx, rename_X, e.apply_symm_apply]

variable [DecidableEq J]

/-- An invertible linear substitution on the formal series algebra. -/
private def frameSubst (A : (Matrix J J F)ˣ) : MvPowerSeries J F ≃ₐ[F] MvPowerSeries J F :=
  AlgEquiv.ofAlgHom (substAlgHom (hasSubst_linearSubst A.val))
    (substAlgHom (hasSubst_linearSubst A⁻¹.val))
    (AlgHom.ext fun f => by
      simp only [AlgHom.comp_apply, substAlgHom_apply, subst_comp_subst_apply
        (hasSubst_linearSubst _) (hasSubst_linearSubst _), linearSubst_mul,
        Units.inv_mul, linearSubst_one, subst_self, id_eq, AlgHom.id_apply])
    (AlgHom.ext fun f => by
      simp only [AlgHom.comp_apply, substAlgHom_apply, subst_comp_subst_apply
        (hasSubst_linearSubst _) (hasSubst_linearSubst _), linearSubst_mul,
        Units.mul_inv, linearSubst_one, subst_self, id_eq, AlgHom.id_apply])

private def alignJet (C : Y.JetChart Z J) (A : (Matrix J J F)ˣ) : Y.JetChart Z J := by
  let := (stalkBase π₀ x₀).toAlgebra
  exact C.trans (frameSubst A)

private lemma alignVelocity (C : Y.JetChart Z J) (A : (Matrix J J F)ˣ) (x : J → F) :
    Y.jetVelocity Z (Y.alignJet Z C A) x = Y.jetVelocity Z C (A.val *ᵥ x) := by
  have h : Y.jetReading Z (Y.alignJet Z C A) x = Y.jetReading Z C (A.val *ᵥ x) := by
    apply RingHom.ext
    intro r
    change ChartTangent.jet (RingHom.id F) x
      (substAlgHom (hasSubst_linearSubst A.val) (Y.jetTaylor Z C r)) = _
    rw [substAlgHom_apply, ChartTangent.jet_subst _ (constantCoeff_linearSubst _),
      jacobian_linearSubst]
    rfl
  apply Y.tangentVector_map_injective Z
  dsimp only
  rw [jetVelocity_map, jetVelocity_map, jetLift, h]
  rfl

/-- In the aligned chart every column has exactly its specified geometric
velocity, not merely a nonzero multiple in the correct direction. -/
theorem exists_jetFrame_with_velocity (U : Y.X.Opens) [Smooth (U.ι ≫ Y.π)]
    (hU : Y.tangentPoint Z ∈ U) (B : Module.Basis J F (Y.TangentSpace Z)) :
    ∃ C : Y.JetChart Z J, (∀ x, Y.jetVelocity Z C x = B.equivFun.symm x) ∧
      ∀ a : Y.returnSubmonoid Z, jacobian (Y.jetSeries Z C a) = Y.tangentMatrix Z B a := by
  obtain ⟨C, r, hr, hx⟩ := Y.exists_jetParameters Z U hU B
  let T := Y.jetVelocityEquiv Z C r hr hx
  let L := B.equivFun.symm.trans T.symm
  have hu : IsUnit (LinearMap.toMatrix' L.toLinearMap) := by
    apply Matrix.mulVec_injective_iff_isUnit.mp
    intro x y he
    rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec] at he
    exact L.injective he
  let C' := Y.alignJet Z C hu.unit
  have h (x : J → F) : Y.jetVelocity Z C' x = B.equivFun.symm x := by
    rw [show C' = _ from rfl, alignVelocity, hu.unit_spec, LinearMap.toMatrix'_mulVec]
    exact T.apply_symm_apply _
  refine ⟨C', h, fun a => ?_⟩
  apply Matrix.mulVec_injective
  funext x
  obtain ⟨w, rfl⟩ := B.equivFun.surjective x
  have he := Y.jetVelocity_action Z C' a (B.equivFun w)
  rw [h, h, LinearEquiv.symm_apply_apply] at he
  rw [LinearEquiv.symm_apply_eq] at he
  rw [he, tangentMatrix_apply]
  exact (LinearMap.toMatrix_mulVec_repr B B _ w).symm

theorem exists_jetFrame (U : Y.X.Opens) [Smooth (U.ι ≫ Y.π)] (hU : Y.tangentPoint Z ∈ U)
    (B : Module.Basis J F (Y.TangentSpace Z)) :
    ∃ C : Disk.Chart (pullback.snd Y.π (genericMap K F)) (Y.geometricPoint Z) J,
      ∀ a : Y.returnSubmonoid Z, jacobian (Y.jetSeries Z C a) = Y.tangentMatrix Z B a := by
  obtain ⟨C, _, hC⟩ := Y.exists_jetFrame_with_velocity Z U hU B
  exact ⟨C, hC⟩

#print axioms exists_jetParameters
#print axioms exists_jetFrame_with_velocity
#print axioms exists_jetFrame
end TorsionFields.Geometry.Model
