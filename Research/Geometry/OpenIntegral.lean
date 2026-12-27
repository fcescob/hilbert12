import Research.Geometry.BranchAtPlace
import Research.Geometry.CofiniteComparison

/-! Integrality of number-field points on a model not assumed proper. -/
noncomputable section
namespace TorsionFields.Geometry.Model
open AlgebraicGeometry CategoryTheory NumberField Filter ReturnComparison VerticalBranch

variable {K D : Type} [Field K] [NumberField K] [Field D] [NumberField D] [Algebra K D]

/-- Extension to the valuation ring at `w`, over the prescribed arithmetic base. -/
def IntegralAt (Y : Model K) (P : Y.Pt D) (w : Place D) : Prop :=
  ∃ Z : Spec (CommRingCat.of (w.valuationSubringAtPrime D)) ⟶ Y.X,
    sp (algebraMap (w.valuationSubringAtPrime D) D) ≫ Z = P.val ∧
      Z ≫ Y.π = valuationBase w

variable {Y : Model K} {P : Y.Pt D} {w : Place D}

/-- The structural equation follows from its generic restriction since the
base is affine and the valuation ring embeds in the field. -/
lemma integralAt_of_extension (Z : Spec (CommRingCat.of (w.valuationSubringAtPrime D)) ⟶ Y.X)
    (hZ : sp (algebraMap (w.valuationSubringAtPrime D) D) ≫ Z = P.val) :
    Y.IntegralAt P w := by
  refine ⟨Z, hZ, ?_⟩
  let O := w.valuationSubringAtPrime D
  obtain ⟨i, hi⟩ := Spec.map_surjective (Z ≫ Y.π)
  obtain ⟨j, hj⟩ := Spec.map_surjective (valuationBase (K := K) w)
  have he : (algebraMap O D).comp i.hom = (algebraMap O D).comp j.hom := by
    apply sp_inj
    rw [sp_comp, sp_comp, show sp i.hom = _ from hi, show sp j.hom = _ from hj,
      ← Category.assoc, hZ, P.property, valuationBase_generic]
  have hij : i = j := CommRingCat.hom_ext (RingHom.ext fun x ↦
    IsFractionRing.injective O D (RingHom.congr_fun he x))
  rw [← hi, hij, hj]

lemma IntegralAt.act (hp : Y.IntegralAt P w) (a : Id K) : Y.IntegralAt (Y.act a P) w := by
  obtain ⟨Z, hZ, hπ⟩ := hp
  refine ⟨Z ≫ Y.ψ a, ?_, ?_⟩
  · rw [← Category.assoc, hZ]; rfl
  · rw [Category.assoc, Y.over, hπ]

variable (Y) in
/-- Transport the local spread to the actual valuation subring of `D`. -/
theorem eventually_integralAt (P : Y.Pt D) : ∀ᶠ w : Place D in cofinite, Y.IntegralAt P w := by
  filter_upwards [Y.eventually_spreads P] with w hw
  obtain ⟨Z, hZ, -⟩ := hw
  let O := w.valuationSubringAtPrime D
  let e := IsLocalization.algEquiv w.asIdeal.primeCompl (PlaceLocal.Local w) O
  have he : (algebraMap O D).comp e.toRingHom = PlaceLocal.incl w := by
    apply IsLocalization.ringHom_ext w.asIdeal.primeCompl
    apply RingHom.ext
    intro x
    change algebraMap O D (e (algebraMap (𝓞 D) _ x)) = PlaceLocal.incl w (algebraMap (𝓞 D) _ x)
    rw [e.commutes, ← IsScalarTower.algebraMap_apply, PlaceLocal.incl_algebraMap]
  apply integralAt_of_extension (sp e.toRingHom ≫ Z)
  rw [← Category.assoc, ← sp_comp, he]
  exact hZ

variable (Y) in
theorem eventually_integralAt_above (P : Y.Pt D) :
    ∀ᶠ v : Place K in cofinite, ∀ w : Place D, w.asIdeal.LiesOver v.asIdeal → Y.IntegralAt P w :=
  eventually_all_above (Y.eventually_integralAt P)

#print axioms IntegralAt
#print axioms integralAt_of_extension
#print axioms IntegralAt.act
#print axioms eventually_integralAt
#print axioms eventually_integralAt_above
end TorsionFields.Geometry.Model
