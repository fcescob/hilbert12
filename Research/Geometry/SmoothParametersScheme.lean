import Research.Geometry.SmoothParameters
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Stalk

/-! Formal parameters at a section of a morphism smooth at the point in question. -/
namespace TorsionFields.Geometry.Disk
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u
variable {O : Type u} [CommRing O] {X : Scheme.{u}} {π : X ⟶ Spec (.of O)}

/-- The coefficient map into a stalk is the composite of localization at the
image point and the map of local rings. No smoothness away from `y` is needed. -/
theorem stalkBase_essFiniteType_formallySmooth [LocallyOfFiniteType π] {y : X}
    (hs : (π.stalkMap y).hom.FormallySmooth) :
    (Spec.preimage (X.fromSpecStalk y ≫ π)).hom.EssFiniteType ∧
    (Spec.preimage (X.fromSpecStalk y ≫ π)).hom.FormallySmooth := by
  rw [← Scheme.SpecMap_stalkMap_fromSpecStalk π, Spec.fromSpecStalk_eq,
    ← Spec.map_comp, Spec.preimage_map, CommRingCat.hom_comp]
  let p : PrimeSpectrum O := π y
  refine ⟨RingHom.EssFiniteType.comp ?_ (LocallyOfFiniteType.stalkMap π y),
    RingHom.FormallySmooth.comp ?_ hs⟩
  · change (algebraMap O ((Spec.structureSheaf O).presheaf.stalk p)).EssFiniteType
    rw [RingHom.essFiniteType_algebraMap]
    exact Algebra.EssFiniteType.of_isLocalization _ p.asIdeal.primeCompl
  · change (algebraMap O ((Spec.structureSheaf O).presheaf.stalk p)).FormallySmooth
    rw [RingHom.formallySmooth_algebraMap]
    exact Algebra.FormallySmooth.of_isLocalization p.asIdeal.primeCompl

variable [IsLocalRing O] {z : Spec (.of O) ⟶ X}

private theorem stalk_section_commutes (hz : z ≫ π = 𝟙 _) (a : O) :
    (Scheme.stalkClosedPointTo z).hom ((Spec.preimage
      (X.fromSpecStalk (z (closedPoint O)) ≫ π)).hom a) = a := by
  have h : Spec.preimage (X.fromSpecStalk (z (closedPoint O)) ≫ π) ≫
      Scheme.stalkClosedPointTo z = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, ← Category.assoc,
      Scheme.Spec_stalkClosedPointTo_fromSpecStalk, hz, Spec.map_id]
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) a

/-- Pointwise smoothness gives a formally étale chart centered on the *whole*
section, not merely on its reduction. -/
theorem exists_formallyEtale_stalk_parameters [LocallyOfFiniteType π] (hz : z ≫ π = 𝟙 _)
    (hs : (π.stalkMap (z (closedPoint O))).hom.FormallySmooth) :
    let y := z (closedPoint O)
    letI := (Spec.preimage (X.fromSpecStalk y ≫ π)).hom.toAlgebra
    ∃ (n : ℕ) (x : Fin n → X.presheaf.stalk y),
      n = Module.finrank (X.presheaf.stalk y) Ω[X.presheaf.stalk y⁄O] ∧
      (∀ i, x i ∈ RingHom.ker (Scheme.stalkClosedPointTo z).hom) ∧
      (MvPolynomial.aeval (R := O) x).toRingHom.FormallyEtale ∧
      Function.Surjective (algebraMap O (ResidueField (X.presheaf.stalk y))) ∧
      (∀ i, x i ∈ maximalIdeal (X.presheaf.stalk y)) := by
  let y := z (closedPoint O)
  let := (Spec.preimage (X.fromSpecStalk y ≫ π)).hom.toAlgebra
  obtain ⟨hf, hs'⟩ := stalkBase_essFiniteType_formallySmooth hs
  have : Algebra.EssFiniteType O (X.presheaf.stalk y) := hf
  have : Algebra.FormallySmooth O (X.presheaf.stalk y) := hs'
  let e : X.presheaf.stalk y →ₐ[O] O := ⟨(Scheme.stalkClosedPointTo z).hom, stalk_section_commutes hz⟩
  exact exists_formallyEtale_parameters e

/-- At the image of the closed point of a section the completed local ring is a
power series ring over the complete base. The smoothness assumption is precisely
membership in the smooth locus when `π` is locally of finite presentation. -/
theorem nonempty_smoothAt_stalkCompletionEquiv [LocallyOfFiniteType π]
    [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O]
    (hz : z ≫ π = 𝟙 _) {y : X} (hy : z (closedPoint O) = y)
    (hs : (π.stalkMap y).hom.FormallySmooth) :
    letI := (Spec.preimage (X.fromSpecStalk y ≫ π)).hom.toAlgebra
    Nonempty (AdicCompletion (maximalIdeal (X.presheaf.stalk y)) (X.presheaf.stalk y) ≃ₐ[O]
      MvPowerSeries (Fin (Module.finrank (X.presheaf.stalk y) Ω[X.presheaf.stalk y⁄O])) O) := by
  subst y
  let y := z (closedPoint O)
  let := (Spec.preimage (X.fromSpecStalk y ≫ π)).hom.toAlgebra
  obtain ⟨hf, hs'⟩ := stalkBase_essFiniteType_formallySmooth hs
  have : Algebra.EssFiniteType O (X.presheaf.stalk y) := hf
  have : Algebra.FormallySmooth O (X.presheaf.stalk y) := hs'
  let e : X.presheaf.stalk y →ₐ[O] O := ⟨(Scheme.stalkClosedPointTo z).hom, stalk_section_commutes hz⟩
  exact nonempty_smoothParametersEquiv e

/-- A smooth rational point over a field has an integral completed local ring. -/
theorem isDomain_stalkCompletion_of_smoothAt {K : Type u} [Field K]
    {f : X ⟶ Spec (.of K)} [LocallyOfFiniteType f] {p : Spec (.of K) ⟶ X}
    (hp : p ≫ f = 𝟙 _) {y : X} (hy : p (closedPoint K) = y)
    (hs : (f.stalkMap y).hom.FormallySmooth) :
    IsDomain (AdicCompletion (maximalIdeal (X.presheaf.stalk y)) (X.presheaf.stalk y)) := by
  let := (Spec.preimage (X.fromSpecStalk y ≫ f)).hom.toAlgebra
  obtain ⟨φ⟩ := nonempty_smoothAt_stalkCompletionEquiv hp hy hs
  have := NoZeroDivisors.to_isDomain
    (MvPowerSeries (Fin (Module.finrank (X.presheaf.stalk y) Ω[X.presheaf.stalk y⁄K])) K)
  exact φ.injective.isDomain φ

#print axioms stalkBase_essFiniteType_formallySmooth
#print axioms exists_formallyEtale_stalk_parameters
#print axioms nonempty_smoothAt_stalkCompletionEquiv
#print axioms isDomain_stalkCompletion_of_smoothAt
end TorsionFields.Geometry.Disk
