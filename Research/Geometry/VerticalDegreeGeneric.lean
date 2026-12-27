import Research.Geometry.VerticalDegree
import Research.Geometry.VerticalDegreeDimension
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.RingTheory.RingHom.FaithfullyFlat

/-! Generic relative dimension and the degree of Frobenius lifts on flat models. -/
noncomputable section
namespace TorsionFields.Geometry.VerticalDegree
open AlgebraicGeometry CategoryTheory IsLocalRing PrimeSpectrum TopologicalSpace
open CoprimeLifting Disk ReturnComparison

variable {O : Type} [CommRing O] [IsDomain O] {X : Scheme.{0}}
  {π : X ⟶ Spec (CommRingCat.of O)} {f : X ⟶ X} {p : O} {Q : ℕ}

private lemma toStalk_injective (x : PrimeSpectrum O) :
    Function.Injective (StructureSheaf.toStalk O x).hom := by
  have := StructureSheaf.IsLocalization.to_stalk O x
  exact IsLocalization.injective _ x.asIdeal.primeCompl_le_nonZeroDivisors

private lemma injective_of_local_flat {A B : Type} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] (g : A →+* B) [IsLocalHom g] (hg : g.Flat) :
    Function.Injective g := by
  let := g.toAlgebra
  have : IsLocalHom (algebraMap A B) := ‹IsLocalHom g›
  have : Module.Flat A B := hg
  exact RingHom.FaithfullyFlat.injective (f := algebraMap A B)
    (RingHom.faithfullyFlat_algebraMap_iff.mpr Module.FaithfullyFlat.of_flat_of_isLocalHom)

lemma stalkBase_injective (π : X ⟶ Spec (CommRingCat.of O)) [Flat π] (y : X) :
    Function.Injective (stalkBase π y) := by
  rw [stalkBase_eq]
  exact (injective_of_local_flat _ (Flat.stalkMap π y)).comp (toStalk_injective (π y))

variable [IsIntegral X]

omit [IsDomain O] in
lemma stalkBase_generic (π : X ⟶ Spec (CommRingCat.of O)) (y : X) :
    stalkBase π (genericPoint X) =
      (algebraMap (X.presheaf.stalk y) X.functionField).comp (stalkBase π y) := by
  apply sp_inj
  rw [sp_comp, sp_stalkBase, sp_stalkBase, ← Category.assoc]
  exact congrArg (· ≫ π) (Scheme.SpecMap_stalkSpecializes_fromSpecStalk
    ((genericPoint_spec X).specializes (Set.mem_univ y))).symm

/-- Relative dimension measured by the transcendence degree of the actual function
field over the fraction field of the base. -/
def genericDimension (π : X ⟶ Spec (CommRingCat.of O)) [Flat π] : ℕ :=
  let i : FractionRing O →+* X.functionField :=
    IsFractionRing.lift (stalkBase_injective π (genericPoint X))
  let := i.toAlgebra
  (Algebra.trdeg (FractionRing O) X.functionField).toNat

private lemma genericDimension_eq (π : X ⟶ Spec (CommRingCat.of O)) [Flat π] (y : X) :
    genericDimension π =
      let := (stalkBase π y).toAlgebra
      (Algebra.trdeg O (X.presheaf.stalk y)).toNat := by
  let D := X.presheaf.stalk y
  let K := FractionRing O
  let L := X.functionField
  let := (stalkBase π y).toAlgebra
  let := (stalkBase π (genericPoint X)).toAlgebra
  let i : K →+* L := IsFractionRing.lift (stalkBase_injective π (genericPoint X))
  let := i.toAlgebra
  have : FaithfulSMul O D := (faithfulSMul_iff_algebraMap_injective _ _).mpr (stalkBase_injective π y)
  have : IsScalarTower O D L := .of_algebraMap_eq' (stalkBase_generic π y)
  have : IsScalarTower O K L := .of_algebraMap_eq fun a ↦
    (IsFractionRing.lift_algebraMap (stalkBase_injective π (genericPoint X)) a).symm
  have hK : Algebra.trdeg O K = 0 :=
    trdeg_eq_zero_iff.mpr (IsLocalization.isAlgebraic K (nonZeroDivisors O))
  have hL : Algebra.trdeg D L = 0 :=
    trdeg_eq_zero_iff.mpr (IsLocalization.isAlgebraic L (nonZeroDivisors D))
  change (Algebra.trdeg K L).toNat = (Algebra.trdeg O D).toNat
  have h := (trdeg_add_eq O K (A := L)).trans (trdeg_add_eq O D (A := L)).symm
  rw [hK, hL, zero_add, add_zero] at h
  exact congrArg Cardinal.toNat h

variable [IsDiscreteValuationRing O] [Flat π]

/-- Every special component of an integral flat model has the generic relative
dimension. No geometric irreducibility hypothesis is needed. -/
theorem residueTrdeg_eq_genericDimension [LocallyOfFiniteType π]
    (hp : maximalIdeal O = Ideal.span {p}) {t : π.fiber (closedPoint O)}
    (ht : t ∈ genericPoints (π.fiber (closedPoint O))) :
    residueTrdeg π (π.fiberι (closedPoint O) t) (π.fiberHomeo (closedPoint O) t).2 =
      genericDimension π := by
  let y := π.fiberι (closedPoint O) t
  have hy : π y = closedPoint O := (π.fiberHomeo (closedPoint O) t).2
  let := (stalkBase π y).toAlgebra
  have : IsLocalHom (algebraMap O (X.presheaf.stalk y)) := stalkBase_isLocalHom hy
  have : Algebra.EssFiniteType O (X.presheaf.stalk y) := stalkBase_essFiniteType π y
  have hp0 : p ≠ 0 := fun h ↦ IsDiscreteValuationRing.not_a_field O (by simp [hp, h])
  have hne : algebraMap O (X.presheaf.stalk y) p ≠ 0 :=
    (map_ne_zero_iff _ (stalkBase_injective π y)).mpr hp0
  have hdim := trdeg_eq_residue hp hne (minimalPrime hp ht)
  rw [genericDimension_eq π y]
  change (@Algebra.trdeg (ResidueField O) (ResidueField (X.presheaf.stalk y)) _ _
    (algebraMap (ResidueField O) (ResidueField (X.presheaf.stalk y))).toAlgebra).toNat = _
  rw [toAlgebra_algebraMap]
  exact congrArg Cardinal.toNat hdim.symm

variable [IsFinite f] [IsDominant f]

/-- Flat, locally finite type case, assuming only that the closed fiber is inhabited. -/
theorem degree_eq_generic [LocallyOfFiniteType π] (h : Reduces π f p Q)
    (hp : maximalIdeal O = Ideal.span {p}) (hne : Nonempty (π.fiber (closedPoint O))) :
    degree f = Q ^ genericDimension π := by
  obtain ⟨z⟩ := hne
  let t := genericPoints.ofComponent ⟨_, irreducibleComponent_mem_irreducibleComponents z⟩
  rw [degree_eq h hp t.2, residueTrdeg_eq_genericDimension hp t.2]

/-- In particular, for a proper flat model no choice of special point is required. -/
theorem degree_eq_proper [IsProper π] (h : Reduces π f p Q)
    (hp : maximalIdeal O = Ideal.span {p}) : degree f = Q ^ genericDimension π := by
  apply degree_eq_generic h hp
  have hc : closedPoint O ∈ Set.range π := π.isClosedMap.isClosed_range.stableUnderSpecialization
    (specializes_closedPoint (π (genericPoint X))) (Set.mem_range_self _)
  obtain ⟨x, hx⟩ := hc
  exact ⟨(π.fiberHomeo (closedPoint O)).symm ⟨x, hx⟩⟩

#print axioms residueTrdeg_eq_genericDimension
#print axioms degree_eq_generic
#print axioms degree_eq_proper
end TorsionFields.Geometry.VerticalDegree
