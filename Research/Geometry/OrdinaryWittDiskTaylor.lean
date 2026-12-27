import Research.Geometry.OrdinaryAffineDataBase
import Research.Geometry.WittChart
import Research.Geometry.TwistedDiskChart
import Research.OrdinaryInverse

/-! Passing from the two affine charts to the semilinear pullback on the
completed stalk. The determinant test uses reduction of the section itself. -/
noncomputable section
namespace TorsionFields.Geometry.Disk
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing ReturnComparison
open Rigidity.Chart

variable {X : Scheme.{0}} {f : X ⟶ X} {W V : X.Opens} {O : Type} [CommRing O]

/-- The two affines need not be invariant: the pullback of a restricted germ
is the germ of the pullback from `V` to `W`. -/
theorem loop_affineGerm_appLE {S : Scheme.{0}} {j : S ⟶ X} {φ : S ⟶ S} {y : S}
    (hf : φ ≫ j = j ≫ f) (hy : φ y = y) (hV : IsAffineOpen V) (hW : IsAffineOpen W)
    (le : W ≤ V) (maps : W ≤ f ⁻¹ᵁ V) (hm : j y ∈ W) (t : Γ(X,V)) :
    loop φ y hy (affineGerm j hm ((X.presheaf.map (homOfLE le).op).hom t)) =
      affineGerm j hm ((f.appLE V W maps).hom t) := by
  let r := (X.presheaf.map (homOfLE le).op).hom
  let u := (f.appLE V W maps).hom
  have hr : sp r ≫ hV.fromSpec = hW.fromSpec := hV.map_fromSpec hW _
  have hu : sp u ≫ hV.fromSpec = hW.fromSpec ≫ f :=
    IsAffineOpen.SpecMap_appLE_fromSpec f hV hW maps
  suffices (loop φ y hy).comp ((affineGerm j hm).comp r) = (affineGerm j hm).comp u from
    RingHom.congr_fun this t
  apply sp_inj
  rw [← cancel_mono hV.fromSpec, sp_comp, sp_comp, sp_comp, Category.assoc,
    Category.assoc, hr, sp_affineGerm, ← Category.assoc, loop_fromSpecStalk,
    Category.assoc, hf, Category.assoc, hu, ← Category.assoc (sp (affineGerm j hm)),
    sp_affineGerm, Category.assoc]

namespace Chart
variable {R : Type} [CommRing R] {π : X ⟶ Spec (.of R)} {i : R →+* O}
  {J : Type} {y : ↥(pullback π (sp i))}
local notation "pr₁" => pullback.fst π (sp i)
local notation "pr₂" => pullback.snd π (sp i)
variable (C : Chart (pullback.snd π (sp i)) y J)

theorem twistedEnd_affineTaylor {φ : pullback π (sp i) ⟶ pullback π (sp i)}
    (hf : φ ≫ pr₁ = pr₁ ≫ f) (hy : φ y = y) (hV : IsAffineOpen V) (hW : IsAffineOpen W)
    (le : W ≤ V) (maps : W ≤ f ⁻¹ᵁ V) (hm : pr₁ y ∈ W) (t : Γ(X,V)) :
    C.twistedEnd φ hy (C.affineTaylor hm ((X.presheaf.map (homOfLE le).op).hom t)) =
      C.affineTaylor hm ((f.appLE V W maps).hom t) := by
  let A := (pullback π (sp i)).presheaf.stalk y
  let l := algebraMap A (AdicCompletion (maximalIdeal A) A)
  exact (C.twistedEnd_germ φ hy _).trans
    (congrArg (fun a ↦ C.ringEquiv (l a)) (loop_affineGerm_appLE hf hy hV hW le maps hm t))

variable [Finite J] [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O]
  [IsNoetherianRing ((pullback π (sp i)).presheaf.stalk y)]

/-- Taking constant terms in a centered chart evaluates affine functions on
precisely the projected section, not just at its special point. -/
theorem sp_constantCoeff_affineTaylor {z : Spec (.of O) ⟶ pullback π (sp i)}
    (hz : z ≫ pr₂ = 𝟙 _) (hzy : z (closedPoint O) = y)
    (hzero : C.pointEquiv O (CenteredPoint.ofSection O hz hzy) = 0)
    (hW : IsAffineOpen W) (hm : pr₁ y ∈ W) :
    sp (MvPowerSeries.constantCoeff.comp (C.affineTaylor hm)) ≫ hW.fromSpec = z ≫ pr₁ := by
  have he : MvPowerSeries.constantCoeff.comp (C.affineTaylor hm) =
      (sectionEval z y hzy).comp (affineGerm pr₁ hm) := by
    apply RingHom.ext
    intro t
    let A := (pullback π (sp i)).presheaf.stalk y
    let l := algebraMap A (AdicCompletion (maximalIdeal A) A)
    have h := C.evalSeries_pointEquiv (CenteredPoint.ofSection O hz hzy)
      (C.ringEquiv (l (affineGerm pr₁ hm t)))
    rw [hzero, evalSeries_zero, RingEquiv.symm_apply_apply, CenteredPoint.completedEval_ofSection,
      Algebra.algebraMap_self, RingHom.id_apply] at h
    exact h
  rw [he, sp_comp, Category.assoc, sp_affineGerm, ← Category.assoc, sp_sectionEval]
end Chart

namespace OrdinaryAffineData
variable {p : ℕ} [Fact p.Prime] {π : X ⟶ Spec (.of ℤ_[p])} (G : OrdinaryAffineData π f)
  {i : ℤ_[p] →+* O} {y : ↥(pullback π (sp i))} {φ : pullback π (sp i) ⟶ pullback π (sp i)}
  {σ : O ≃+* O}
local notation "pr₁" => pullback.fst π (sp i)
local notation "pr₂" => pullback.snd π (sp i)

/-- The divided linear term is the divided affine matrix evaluated on the lifted
section. Its reduction has determinant nonzero by the ordinary point condition. -/
theorem exists_ordinary_linear [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O]
    [IsNoetherianRing ((pullback π (sp i)).presheaf.stalk y)]
    {z : Spec (.of O) ⟶ pullback π (sp i)} (hz : z ≫ pr₂ = 𝟙 _) (hzy : z (closedPoint O) = y)
    (r : O →+* G.k) [IsLocalHom r] (hr : sp r ≫ z ≫ pr₁ = G.point)
    (hf : φ ≫ pr₁ = pr₁ ≫ f) (hσ : φ ≫ pr₂ = pr₂ ≫ sp σ.toRingHom) (hy : φ y = y)
    (C : Chart pr₂ y (Fin G.n)) (hzero : C.pointEquiv O (CenteredPoint.ofSection O hz hzy) = 0)
    (hm : pr₁ y ∈ G.W) (hC : ∀ j, C.affineTaylor hm (G.s j) = MvPowerSeries.X j +
      MvPowerSeries.C (MvPowerSeries.constantCoeff (C.affineTaylor hm (G.s j)))) :
    ∃ A : Matrix (Fin G.n) (Fin G.n) O, IsUnit A ∧
      jacobian (fun j ↦ C.twistedEnd φ hy (MvPowerSeries.X j)) = p • A := by
  let := (Spec.preimage (G.hW.fromSpec ≫ π)).hom.toAlgebra
  let E := MvPowerSeries.constantCoeff.comp (C.affineTaylor hm)
  have he : r.comp E = G.e := by
    apply sp_inj
    rw [← cancel_mono G.hW.fromSpec, sp_comp, Category.assoc,
      show sp E ≫ G.hW.fromSpec = _ from C.sp_constantCoeff_affineTaylor hz hzy hzero G.hW hm]
    exact hr
  let B := ordinaryAffineMatrix (p := p) G.s G.g G.b
  refine ⟨E.mapMatrix B, ?_, ?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det]
    apply isUnit_of_map_unit r
    rw [← RingHom.comp_apply, he, isUnit_iff_ne_zero]
    exact G.nonvanishing
  · ext a b
    have ht := C.twistedEnd_affineTaylor hf hy G.hV G.hW G.le G.maps hm (G.t a)
    change C.twistedEnd φ hy (C.affineTaylor hm (G.s a)) = _ at ht
    rw [hC a, map_add, C.twistedEnd_scalar hσ hy] at ht
    have hl := C.affineTaylor_linear G.hW rfl hm G.s G.b G.hb hC
      ((f.appLE G.V G.W G.maps).hom (G.t a)) b
    rw [← ht, map_add, MvPowerSeries.coeff_C, ite_eq_right (Finsupp.single_ne_zero.mpr one_ne_zero),
      add_zero, G.differential, map_mul, map_natCast, map_mul, map_natCast] at hl
    rw [jacobian_apply, hl, Matrix.smul_apply, nsmul_eq_mul]
    rfl

#print axioms loop_affineGerm_appLE
#print axioms Chart.twistedEnd_affineTaylor
#print axioms Chart.sp_constantCoeff_affineTaylor
#print axioms exists_ordinary_linear
end OrdinaryAffineData
end TorsionFields.Geometry.Disk
