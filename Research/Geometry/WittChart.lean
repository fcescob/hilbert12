import Research.Geometry.WittChartParameters

/-! A chart on the base-changed scheme centered on the whole lifted section. -/
noncomputable section
namespace TorsionFields.Geometry.Disk
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing ReturnComparison

variable {R O J : Type} [CommRing R] [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
  {X : Scheme.{0}} (π : X ⟶ Spec (.of R)) (i : R →+* O) {W : X.Opens} [Algebra R Γ(X, W)]
  (hW : IsAffineOpen W) (hA : algebraMap R Γ(X, W) = (Spec.preimage (hW.fromSpec ≫ π)).hom)
  (t : J → Γ(X, W)) (b : Module.Basis J Γ(X, W) Ω[Γ(X, W)⁄R])
  (hb : ∀ j, b j = KaehlerDifferential.D R Γ(X, W) (t j))
local notation "j₁" => pullback.fst π (sp i)
local notation "π₁" => pullback.snd π (sp i)

include hA hb in
omit [IsLocalRing O] in
theorem affineGerm_isNoetherian [Algebra.Smooth R Γ(X, W)] {y : ↥(pullback π (sp i))}
    (hy : j₁ y ∈ W) : IsNoetherianRing ((pullback π (sp i)).presheaf.stalk y) := by
  let := (stalkBase π₁ y).toAlgebra
  have := (affineGerm_smooth_basis hW hA hy t b hb).1
  exact Algebra.EssFiniteType.isNoetherianRing O _

variable [Finite J] [IsAdicComplete (maximalIdeal O) O]
  {z : Spec (.of O) ⟶ pullback π (sp i)}
local notation "y₁" => z (closedPoint O)

/-- The pullbacks of the chosen affine coordinates differ from the formal
variables by precisely their values on the lifted section. -/
theorem exists_wittChart [Algebra.Smooth R Γ(X, W)]
    (hz : z ≫ π₁ = 𝟙 _) (hy : j₁ y₁ ∈ W) :
    letI := affineGerm_isNoetherian π i hW hA t b hb hy
    ∃ C : Chart π₁ y₁ J, C.pointEquiv O (CenteredPoint.ofSection O hz rfl) = 0 ∧
      ∀ j, C.affineTaylor hy (t j) = MvPowerSeries.X j +
        MvPowerSeries.C (MvPowerSeries.constantCoeff (C.affineTaylor hy (t j))) := by
  let S := (pullback π (sp i)).presheaf.stalk y₁
  let := (stalkBase π₁ y₁).toAlgebra
  have := affineGerm_isNoetherian π i hW hA t b hb hy
  obtain ⟨_, hs, c, hc⟩ := affineGerm_smooth_basis hW hA hy t b hb
  let e : S →ₐ[O] O := ⟨sectionEval z y₁ rfl, sectionEval_stalkBase hz rfl⟩
  let s (j : J) := affineGerm j₁ hy (t j)
  let x (j : J) := s j - algebraMap O S (e (s j))
  obtain ⟨φ, hker, hφ⟩ := completion_of_exact_frame e s c hc
  let C : Chart π₁ y₁ J := φ
  have hx (j : J) : C.ringEquiv (algebraMap S _ (x j)) = MvPowerSeries.X j := hφ j
  refine ⟨C, C.pointEquiv_section O hz rfl (x := x) hker hx, fun j => ?_⟩
  have hv : C.affineTaylor hy (t j) = MvPowerSeries.X j + MvPowerSeries.C (e (s j)) := by
    change C.ringEquiv (algebraMap S _ (s j)) = _
    rw [← hx j, ← C.apply_base, ← map_add, ← map_add]
    exact congrArg (fun r => C.ringEquiv (algebraMap S _ r)) (sub_add_cancel _ _).symm
  rw [hv, map_add, MvPowerSeries.constantCoeff_X, MvPowerSeries.constantCoeff_C, zero_add]

include hA hb in
/-- Variant for a formally étale polynomial chart on a finite-type open,
so the source algebra's smoothness need not be supplied separately. -/
theorem exists_wittChart_of_formallyEtale [IsNoetherianRing R] [LocallyOfFiniteType π]
    (ht : (MvPolynomial.aeval (R := R) t).toRingHom.FormallyEtale)
    (hz : z ≫ π₁ = 𝟙 _) (hy : j₁ y₁ ∈ W) :
    letI := LocallyOfFiniteType.isLocallyNoetherian π₁
    ∃ C : Chart π₁ y₁ J, C.pointEquiv O (CenteredPoint.ofSection O hz rfl) = 0 ∧
      ∀ j, C.affineTaylor hy (t j) = MvPowerSeries.X j +
        MvPowerSeries.C (MvPowerSeries.constantCoeff (C.affineTaylor hy (t j))) := by
  have hft : Algebra.FiniteType R Γ(X, W) := by
    rw [← RingHom.finiteType_algebraMap, hA]
    apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)
      (φ := Spec.preimage (hW.fromSpec ≫ π))).mp
    rw [Spec.map_preimage]
    infer_instance
  have : Algebra.Smooth R Γ(X, W) := by
    let f := MvPolynomial.aeval (R := R) t
    let := f.toRingHom.toAlgebra
    have : IsScalarTower R (MvPolynomial J R) Γ(X, W) := .of_algebraMap_eq' f.comp_algebraMap.symm
    have : Algebra.FormallyEtale (MvPolynomial J R) Γ(X, W) := ht
    exact ⟨.comp R (MvPolynomial J R) _, Algebra.FinitePresentation.of_finiteType.mp hft⟩
  exact exists_wittChart π i hW hA t b hb hz hy

#print axioms exists_wittChart
#print axioms exists_wittChart_of_formallyEtale
end TorsionFields.Geometry.Disk
