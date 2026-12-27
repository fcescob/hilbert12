import Research.Geometry.VerticalBranch
import Research.Geometry.VerticalDegreeGeneric

/-! Multiplicities on the special fiber and the degree of a finite map at
an isolated inverse image. The special fiber need not be reduced. -/
noncomputable section
namespace TorsionFields.Geometry.VerticalBranch
open AlgebraicGeometry CategoryTheory IsLocalRing PrimeSpectrum TopologicalSpace
open CoprimeLifting Disk ReturnComparison VerticalDegree

variable {O : Type} [CommRing O] {D E : Scheme.{0}}
  {πD : D ⟶ Spec (CommRingCat.of O)} {πE : E ⟶ Spec (CommRingCat.of O)} {p : O} {y : D}

lemma stalkBase_comp (g : D ⟶ E) (πE : E ⟶ Spec (CommRingCat.of O)) (y : D) :
    stalkBase (g ≫ πE) y = (g.stalkMap y).hom.comp (stalkBase πE (g y)) := by
  apply sp_inj
  rw [sp_comp, sp_stalkBase, sp_stalkBase, ← Category.assoc]
  exact congrArg (· ≫ πE) (Scheme.SpecMap_stalkMap_fromSpecStalk g).symm

/-- The extension of a local pullback to fraction fields is the function field map. -/
lemma functionFieldHom_stalk [IsIntegral D] [IsIntegral E] (g : D ⟶ E) [IsDominant g]
    (y : D) (a : E.presheaf.stalk (g y)) :
    (functionFieldHom g).hom (algebraMap (E.presheaf.stalk (g y)) E.functionField a) =
      algebraMap (D.presheaf.stalk y) D.functionField ((g.stalkMap y).hom a) := by
  let h : genericPoint D ⤳ y := (genericPoint_spec D).specializes trivial
  let h' : genericPoint E ⤳ g y := (genericPoint_spec E).specializes trivial
  have he : E.presheaf.stalkSpecializes h' ≫ functionFieldHom g =
      g.stalkMap y ≫ D.presheaf.stalkSpecializes h := by
    rw [functionFieldHom, ← Scheme.Hom.stalkSpecializes_stalkMap,
      TopCat.Presheaf.stalkSpecializes_comp_assoc]
  exact ConcreteCategory.congr_hom he a

lemma degree_eq_finrank_stalk [IsIntegral D] [IsIntegral E] (g : D ⟶ E) [IsDominant g]
    (y : D) : degree g =
      @Module.finrank (E.presheaf.stalk (g y)) (D.presheaf.stalk y) _ _ (g.stalkMap y).hom.toModule := by
  let A := E.presheaf.stalk (g y)
  let B := D.presheaf.stalk y
  let := (g.stalkMap y).hom.toAlgebra
  let := (functionFieldHom g).hom.toAlgebra
  let := ((algebraMap B D.functionField).comp (g.stalkMap y).hom).toAlgebra
  have : IsScalarTower A B D.functionField := .of_algebraMap_eq' rfl
  have : IsScalarTower A E.functionField D.functionField :=
    .of_algebraMap_eq fun a ↦ (functionFieldHom_stalk g y a).symm
  exact IsFractionRing.finrank_eq A E.functionField B D.functionField

/-- The length of the *scheme-theoretic* special fiber at the given point. -/
def specialLength (πD : D ⟶ Spec (CommRingCat.of O)) (p : O) (y : D) : ℕ :=
  (Module.length (D.presheaf.stalk y) ((D.presheaf.stalk y) ⧸ Ideal.span {stalkBase πD y p})).toNat

section Fiber
variable [IsLocalRing O]

/-- A point of the total space generic in an irreducible component of its special fiber. -/
def SpecialGeneric (πD : D ⟶ Spec (CommRingCat.of O)) (y : D) : Prop :=
  ∃ t ∈ genericPoints (πD.fiber (closedPoint O)), πD.fiberι (closedPoint O) t = y

lemma specialGeneric_iff : SpecialGeneric πD y ↔ πD y = closedPoint O ∧
    ∀ z : D, πD z = closedPoint O → z ⤳ y → z = y := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨(πD.fiberHomeo (closedPoint O) t).2, fun _ ↦ eq_of_specializes_fiber πD ht⟩
  · rintro ⟨hy, h⟩
    obtain ⟨z, rfl⟩ := show y ∈ Set.range (πD.fiberι (closedPoint O)) by
      rw [πD.range_fiberι (closedPoint O)]; exact hy
    let t := genericPoints.ofComponent ⟨_, irreducibleComponent_mem_irreducibleComponents z⟩
    have ht : t.val ⤳ z := (isIrreducible_irreducibleComponent.isGenericPoint_genericPoint
      isClosed_irreducibleComponent).specializes mem_irreducibleComponent
    exact ⟨_, t.2, h _ (πD.fiberHomeo (closedPoint O) t).2
      (ht.map (πD.fiberι (closedPoint O)).continuous)⟩

lemma SpecialGeneric.over (hy : SpecialGeneric πD y) : πD y = closedPoint O :=
  (specialGeneric_iff.mp hy).1

lemma SpecialGeneric.minimalPrime (hy : SpecialGeneric πD y) (hp : maximalIdeal O = Ideal.span {p}) :
    maximalIdeal (D.presheaf.stalk y) ∈ (Ideal.span {stalkBase πD y p}).minimalPrimes := by
  obtain ⟨t, ht, rfl⟩ := hy
  exact VerticalDegree.minimalPrime hp ht

lemma SpecialGeneric.krullDimLE_one [IsNoetherianRing (D.presheaf.stalk y)]
    (hy : SpecialGeneric πD y) (hp : maximalIdeal O = Ideal.span {p}) :
    Ring.KrullDimLE 1 (D.presheaf.stalk y) := by
  rw [Ring.krullDimLE_iff, ← maximalIdeal_height_eq_ringKrullDim]
  exact WithBot.coe_le_coe.mpr (by
    simpa using Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ (hy.minimalPrime hp))

end Fiber

variable [IsDomain O] [IsDiscreteValuationRing O]

private lemma uniformizer_ne_zero [Flat πD] (hp : maximalIdeal O = Ideal.span {p}) (y : D) :
    stalkBase πD y p ≠ 0 := by
  refine (map_ne_zero_iff _ (stalkBase_injective πD y)).mpr ?_
  exact fun h ↦ IsDiscreteValuationRing.not_a_field O (by simp [hp, h])

private lemma stalk_noetherian (πD : D ⟶ Spec (CommRingCat.of O)) [LocallyOfFiniteType πD]
    (y : D) : IsNoetherianRing (D.presheaf.stalk y) := by
  let := (stalkBase πD y).toAlgebra
  have : Algebra.EssFiniteType O (D.presheaf.stalk y) := stalkBase_essFiniteType πD y
  exact Algebra.EssFiniteType.isNoetherianRing O _

variable [IsIntegral D]

lemma specialLength_pos [Flat πD] [LocallyOfFiniteType πD] (hp : maximalIdeal O = Ideal.span {p})
    (hy : SpecialGeneric πD y) : 0 < specialLength πD p y := by
  have := stalk_noetherian πD y
  have := hy.krullDimLE_one hp
  apply ENat.toNat_pos
  · rw [Ne, Module.length_eq_zero_iff, Submodule.Quotient.subsingleton_iff,
      Ideal.span_singleton_eq_top]
    exact (hy.minimalPrime hp).1.2 (Ideal.subset_span rfl)
  · exact Ring.ord_ne_top (mem_nonZeroDivisors_iff_ne_zero.mpr (uniformizer_ne_zero hp y))

lemma SpecialGeneric.residueTrdeg_eq [Flat πD] [LocallyOfFiniteType πD]
    (hy : SpecialGeneric πD y) (hp : maximalIdeal O = Ideal.span {p}) :
    residueTrdeg πD y hy.over = genericDimension πD := by
  obtain ⟨t, ht, rfl⟩ := hy
  exact residueTrdeg_eq_genericDimension hp ht

/-- At a singleton fiber the local vertical rank counts the entire generic degree. -/
theorem degree_mul_specialLength_of_singleton [IsIntegral E] [LocallyOfFiniteType πE] [Flat πE]
    (g : D ⟶ E) [IsFinite g] [IsDominant g] (hg : g ≫ πE = πD)
    (hp : maximalIdeal O = Ideal.span {p}) (hy : SpecialGeneric πE (g y))
    (hs : g ⁻¹' {g y} = {y}) :
    degree g * specialLength πE p (g y) = g.residueDegree y * specialLength πD p y := by
  have := stalk_noetherian πE (g y)
  have := hy.krullDimLE_one hp
  have he : (g.stalkMap y).hom (stalkBase πE (g y) p) = stalkBase πD y p := by
    rw [← hg, stalkBase_comp, RingHom.comp_apply]
  have h := Rigidity.VerticalRank.finrank_mul_length (g.stalkMap y).hom
    (stalkMap_finite g y hs) (stalkMap_injective g y hs)
    (uniformizer_ne_zero (πD := πE) hp (g y))
  rw [he] at h
  rw [degree_eq_finrank_stalk g y]
  have e := congrArg ENat.toNat h
  simp only [ENat.toNat_mul, ENat.toNat_natCast] at e
  exact e

#print axioms degree_eq_finrank_stalk
#print axioms specialLength_pos
#print axioms degree_mul_specialLength_of_singleton
end TorsionFields.Geometry.VerticalBranch
