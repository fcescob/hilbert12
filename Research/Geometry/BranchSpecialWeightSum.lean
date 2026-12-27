import Research.Geometry.BranchSpecialWeightFrobenius

/-! A choice-free weight, adding the multiplicities of every special component. -/
noncomputable section
namespace TorsionFields.Geometry.VerticalBranch
open AlgebraicGeometry CategoryTheory IsLocalRing PrimeSpectrum TopologicalSpace
open CoprimeLifting Disk VerticalDegree

variable {O : Type} [CommRing O] {D E X : Scheme.{0}} {p : O}

section Points
variable [IsLocalRing O] [IsNoetherianRing O]

lemma finite_specialGeneric (πD : D ⟶ Spec (CommRingCat.of O)) [LocallyOfFiniteType πD]
    [QuasiCompact πD] : {y : D | SpecialGeneric πD y}.Finite := by
  have : IsLocallyNoetherian D := LocallyOfFiniteType.isLocallyNoetherian πD
  have : CompactSpace D := ⟨QuasiCompact.isCompact_preimage (f := πD) _ isOpen_univ isCompact_univ⟩
  have : AlgebraicGeometry.IsNoetherian D := {}
  have : NoetherianSpace (πD.fiber (closedPoint O)) :=
    (πD.fiberHomeo (closedPoint O)).isInducing.noetherianSpace
  exact (genericPoints.finite NoetherianSpace.finite_irreducibleComponents).image
    (πD.fiberι (closedPoint O))

/-- The special generic points, viewed as points of the total space. -/
def specialPoints (πD : D ⟶ Spec (CommRingCat.of O)) [LocallyOfFiniteType πD]
    [QuasiCompact πD] : Finset D := (finite_specialGeneric πD).toFinset

lemma mem_specialPoints {πD : D ⟶ Spec (CommRingCat.of O)} [LocallyOfFiniteType πD]
    [QuasiCompact πD] {y : D} : y ∈ specialPoints πD ↔ SpecialGeneric πD y :=
  (finite_specialGeneric πD).mem_toFinset

lemma specialPoints_nonempty [IsIntegral D] (πD : D ⟶ Spec (CommRingCat.of O)) [IsProper πD] :
    (specialPoints πD).Nonempty := by
  have hc : closedPoint O ∈ Set.range πD :=
    πD.isClosedMap.isClosed_range.stableUnderSpecialization
      (specializes_closedPoint (πD (genericPoint D))) (Set.mem_range_self _)
  obtain ⟨x, hx⟩ := hc
  let z := (πD.fiberHomeo (closedPoint O)).symm ⟨x, hx⟩
  let t := genericPoints.ofComponent ⟨_, irreducibleComponent_mem_irreducibleComponents z⟩
  exact ⟨_, mem_specialPoints.mpr ⟨_, t.2, rfl⟩⟩

/-- No choice of special component or assumption on its geometric irreducibility. -/
def specialWeight (πD : D ⟶ Spec (CommRingCat.of O)) [LocallyOfFiniteType πD]
    [QuasiCompact πD] (p : O) : ℕ := ∑ y ∈ specialPoints πD, specialLength πD p y

end Points

variable [IsDomain O] [IsDiscreteValuationRing O] [IsIntegral D]

lemma specialWeight_pos (πD : D ⟶ Spec (CommRingCat.of O)) [IsProper πD] [Flat πD]
    (hp : maximalIdeal O = Ideal.span {p}) : 0 < specialWeight πD p :=
  Finset.sum_pos (fun _ hy ↦ specialLength_pos hp (mem_specialPoints.mp hy))
    (specialPoints_nonempty πD)

variable {i : D ⟶ X} {j : E ⟶ X} {π : X ⟶ Spec (CommRingCat.of O)}
  {f : X ⟶ X} {g : D ⟶ E} {Q : ℕ} [IsIntegral E] [IsClosedImmersion i] [IsClosedImmersion j]
  [LocallyOfFiniteType π] [QuasiCompact π] [IsFinite g] [IsDominant g]

/-- The finite restriction induces a bijection on special components. Summing
the local rank identities along that bijection gives the weight transformation. -/
theorem degree_mul_specialWeight [Flat (i ≫ π)] [Flat (j ≫ π)] (h : Reduces π f p Q)
    (sq : g ≫ j = i ≫ f) (hp : maximalIdeal O = Ideal.span {p}) :
    degree g * specialWeight (j ≫ π) p = Q ^ genericDimension (i ≫ π) * specialWeight (i ≫ π) p := by
  rw [specialWeight, specialWeight, Finset.mul_sum, Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun y _ ↦ g y) ?_ ?_ ?_ ?_
  · intro y hy
    exact mem_specialPoints.mpr ((specialGeneric_restrict_iff h sq hp).mpr (mem_specialPoints.mp hy))
  · intro y hy z _ he
    symm
    change z ∈ ({y} : Set D)
    rw [← restriction_special_singleton h sq hp (mem_specialPoints.mp hy).over]
    exact he.symm
  · intro z hz
    obtain ⟨y, rfl⟩ := g.surjective z
    exact ⟨y, mem_specialPoints.mpr ((specialGeneric_restrict_iff h sq hp).mp
      (mem_specialPoints.mp hz)), rfl⟩
  · intro y hy
    exact (degree_mul_specialLength h sq hp (mem_specialPoints.mp hy)).symm

#print axioms specialWeight_pos
#print axioms degree_mul_specialWeight
end TorsionFields.Geometry.VerticalBranch
