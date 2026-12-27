import Research.Geometry.VerticalDegreeField
import Research.Geometry.StalkFinite
import Research.Geometry.StalkFrobenius
import Research.VerticalRank
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-! The degree of a finite Frobenius lift from any generic point of its closed fiber. -/
noncomputable section
namespace TorsionFields.Geometry.VerticalDegree
open AlgebraicGeometry CategoryTheory IsLocalRing PrimeSpectrum TopologicalSpace
open CoprimeLifting Disk ReturnComparison

section Local
variable {D K : Type*} [CommRing D] [IsLocalRing D]
  [Field K] [Algebra D K] [IsFractionRing D K]

/-- The case of a model supported entirely in the closed fiber: its generic stalk is a
field, so the residue map already identifies the two degrees. -/
private lemma degree_at_field (F : K →+* K) (σ : D →+* D) [IsLocalHom σ]
    (hc : ∀ a, F (algebraMap D K a) = algebraMap D K (σ a)) (hm : maximalIdeal D = ⊥) :
    fieldDegree F = fieldDegree (ResidueField.map σ) := by
  have hi : Function.Injective (residue D) := (RingHom.injective_iff_ker_eq_bot _).mpr
    (ker_residue.trans hm)
  let i : K →+* ResidueField D := IsFractionRing.lift hi
  have hi' (a : D) : i (algebraMap D K a) = residue D a := IsFractionRing.lift_algebraMap hi a
  have hd : fieldDegree i = 1 := by
    let := i.toAlgebra
    apply Module.finrank_of_bijective_algebraMap
    refine ⟨i.injective, fun x ↦ ?_⟩
    obtain ⟨a, rfl⟩ := residue_surjective x
    exact ⟨_, hi' a⟩
  have he : i.comp F = (ResidueField.map σ).comp i := by
    apply IsFractionRing.ringHom_ext (A := D)
    intro a
    rw [RingHom.comp_apply, hc, hi', RingHom.comp_apply, hi', ResidueField.map_residue]
  have h := congrArg fieldDegree he
  rwa [fieldDegree_comp, fieldDegree_comp, hd, mul_one, one_mul] at h

variable [IsDomain D]

/-- The uniformizer need not remain nonzero. Its ideal only needs to have closed
support in the local scheme. -/
lemma degree_eq_residue [IsNoetherianRing D] (F : K →+* K) (σ : D →+* D) [IsLocalHom σ]
    (hc : ∀ a, F (algebraMap D K a) = algebraMap D K (σ a))
    (hfin : σ.Finite) (hi : Function.Injective σ) {p : D} (hfix : σ p = p)
    (hm : maximalIdeal D ∈ (Ideal.span {p}).minimalPrimes) :
    fieldDegree F = fieldDegree (ResidueField.map σ) := by
  by_cases hp : p = 0
  · apply degree_at_field F σ hc
    exact bot_unique (hm.2 ⟨inferInstance, by simp [hp]⟩ bot_le)
  have : Ring.KrullDimLE 1 D := by
    rw [Ring.krullDimLE_iff, ← maximalIdeal_height_eq_ringKrullDim]
    exact WithBot.coe_le_coe.mpr (by
      simpa using Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hm)
  have he : F = IsFractionRing.map hi := by
    apply IsFractionRing.ringHom_ext (A := D)
    intro a
    exact (hc a).trans
      (IsLocalization.map_eq (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective σ hi) a).symm
  rw [he]
  exact Rigidity.VerticalRank.fractionRing_finrank_eq_residueField K σ hfin hi hp
    (hm.1.2 (Ideal.subset_span rfl)) hfix

end Local

variable {X : Scheme.{0}} {O : Type} [CommRing O]
  {π : X ⟶ Spec (CommRingCat.of O)} {f : X ⟶ X} {p : O} {Q : ℕ}

private lemma toStalk_essFiniteType (x : PrimeSpectrum O) :
    (StructureSheaf.toStalk O x).hom.EssFiniteType := by
  have := StructureSheaf.IsLocalization.to_stalk O x
  exact RingHom.essFiniteType_algebraMap.mpr
    (Algebra.EssFiniteType.of_isLocalization _ x.asIdeal.primeCompl)

lemma stalkBase_eq (π : X ⟶ Spec (CommRingCat.of O)) (y : X) :
    stalkBase π y = (π.stalkMap y).hom.comp (StructureSheaf.toStalk O (π y)).hom := by
  let i : CommRingCat.of O ⟶ (Spec (CommRingCat.of O)).presheaf.stalk (π y) :=
    StructureSheaf.toStalk O (π y)
  apply sp_inj
  change sp (stalkBase π y) = Spec.map (i ≫ π.stalkMap y)
  rw [sp_stalkBase, Spec.map_comp, ← Scheme.SpecMap_stalkMap_fromSpecStalk π,
    Spec.fromSpecStalk_eq']
  rfl

lemma stalkBase_essFiniteType (π : X ⟶ Spec (CommRingCat.of O)) [LocallyOfFiniteType π]
    (y : X) : (stalkBase π y).EssFiniteType := by
  rw [stalkBase_eq]
  exact (toStalk_essFiniteType (π y)).comp (LocallyOfFiniteType.stalkMap π y)

/-- Pullback on the function field is the extension of pullback on any fixed stalk. -/
lemma functionFieldHom_loop [IsIntegral X] [IsDominant f] {y : X} (hy : f y = y)
    (a : X.presheaf.stalk y) :
    (functionFieldHom f).hom (algebraMap (X.presheaf.stalk y) X.functionField a) =
      algebraMap (X.presheaf.stalk y) X.functionField (loop f y hy a) := by
  let h : genericPoint X ⤳ y := (genericPoint_spec X).specializes trivial
  have he : X.presheaf.stalkSpecializes h ≫ functionFieldHom f =
      X.presheaf.stalkSpecializes (specializes_of_eq hy) ≫ f.stalkMap y ≫
        X.presheaf.stalkSpecializes h := by
    rw [functionFieldHom, ← Scheme.Hom.stalkSpecializes_stalkMap,
      TopCat.Presheaf.stalkSpecializes_comp_assoc, TopCat.Presheaf.stalkSpecializes_comp_assoc]
  exact ConcreteCategory.congr_hom he a

lemma eq_of_specializes_fiber {S : Scheme.{0}} (g : X ⟶ S) {s : S}
    {t : g.fiber s} (ht : t ∈ genericPoints (g.fiber s)) {z : X} (hz : g z = s)
    (hs : z ⤳ g.fiberι s t) : z = g.fiberι s t := by
  obtain ⟨u, rfl⟩ := show z ∈ Set.range (g.fiberι s) by rw [g.range_fiberι]; exact hz
  have hu : u ⤳ t := (g.fiberι s).isEmbedding.isInducing.specializes_iff.mp hs
  have htu : t ⤳ u := specializes_iff_closure_subset.mpr
    (ht.2 isIrreducible_singleton.closure (specializes_iff_closure_subset.mp hu))
  exact congrArg (g.fiberι s) (hu.antisymm htu).eq

variable [IsLocalRing O]

/-- The generic-point hypothesis makes the maximal ideal minimal over the
uniformizer, without requiring the scheme-theoretic fiber to be reduced. -/
lemma minimalPrime (hp : maximalIdeal O = Ideal.span {p}) {t : π.fiber (closedPoint O)}
    (ht : t ∈ genericPoints (π.fiber (closedPoint O))) :
    let y := π.fiberι (closedPoint O) t
    maximalIdeal (X.presheaf.stalk y) ∈ (Ideal.span {stalkBase π y p}).minimalPrimes := by
  let y := π.fiberι (closedPoint O) t
  have hy : π y = closedPoint O := (π.fiberHomeo (closedPoint O) t).2
  refine ⟨⟨inferInstance, (Ideal.span_singleton_le_iff_mem _).mpr ?_⟩, ?_⟩
  · have h : p ∈ (π y).asIdeal := by
      rw [hy]; change p ∈ maximalIdeal O; rw [hp]; exact Ideal.subset_span rfl
    rwa [← comap_stalkBase π y] at h
  · intro P hP _
    let z : Spec (X.presheaf.stalk y) := ⟨P, hP.1⟩
    have hz : π (X.fromSpecStalk y z) = closedPoint O := by
      rw [← Scheme.Hom.comp_apply, ← sp_stalkBase]
      apply PrimeSpectrum.ext
      apply le_antisymm (le_maximalIdeal (PrimeSpectrum.isPrime _).ne_top)
      change maximalIdeal O ≤ P.comap (stalkBase π y)
      rw [hp, Ideal.span_singleton_le_iff_mem]
      exact hP.2 (Ideal.subset_span rfl)
    have hs : X.fromSpecStalk y z ⤳ y := by
      change X.fromSpecStalk y z ∈ {x | x ⤳ y}
      rw [← Scheme.range_fromSpecStalk]
      exact Set.mem_range_self _
    have he := (X.fromSpecStalk y).injective
      ((eq_of_specializes_fiber π ht hz hs).trans Scheme.fromSpecStalk_closedPoint.symm)
    exact (congrArg PrimeSpectrum.asIdeal he).ge

/-- Transcendence degree at a point in the closed fiber, with its actual coefficient map. -/
def residueTrdeg (π : X ⟶ Spec (CommRingCat.of O)) (y : X) (hy : π y = closedPoint O) : ℕ :=
  let : IsLocalHom (stalkBase π y) := stalkBase_isLocalHom hy
  let := (ResidueField.map (stalkBase π y)).toAlgebra
  (Algebra.trdeg (ResidueField O) (ResidueField (X.presheaf.stalk y))).toNat

variable [IsNoetherianRing O] [LocallyOfFiniteType π] [IsIntegral X] [IsFinite f] [IsDominant f]

/-- A finite dominant Frobenius lift has degree `Q ^ d` at *every* generic point of the
closed fiber. The Frobenius hypothesis is the affine-test identity on the full fiber.
This applies to a DVR and does not require flatness, properness, normality or smoothness. -/
theorem degree_eq (h : Reduces π f p Q) (hp : maximalIdeal O = Ideal.span {p})
    {t : π.fiber (closedPoint O)} (ht : t ∈ genericPoints (π.fiber (closedPoint O))) :
    degree f = Q ^ residueTrdeg π (π.fiberι (closedPoint O) t) (π.fiberHomeo (closedPoint O) t).2 := by
  let y := π.fiberι (closedPoint O) t
  have hy : π y = closedPoint O := (π.fiberHomeo (closedPoint O) t).2
  have hpy : p ∈ (π y).asIdeal := by
    rw [hy]; change p ∈ maximalIdeal O; rw [hp]; exact Ideal.subset_span rfl
  obtain ⟨hf, hs, hm, hfix, hpow⟩ := h.special hpy
  have hft := stalkBase_essFiniteType π y
  let := (stalkBase π y).toAlgebra
  have : Algebra.EssFiniteType O (X.presheaf.stalk y) := hft
  have : IsNoetherianRing (X.presheaf.stalk y) := Algebra.EssFiniteType.isNoetherianRing O _
  have : IsLocalHom (stalkBase π y) := stalkBase_isLocalHom hy
  let := (ResidueField.map (stalkBase π y)).toAlgebra
  have : Algebra.EssFiniteType (ResidueField O) (ResidueField (X.presheaf.stalk y)) :=
    hft.residueFieldMap
  refine (degree_eq_residue (functionFieldHom f).hom (loop f y hf)
    (functionFieldHom_loop hf) (loop_finite f y hf hs) (loop_injective f y hf hs)
    (hfix p) (minimalPrime hp ht)).trans ?_
  apply fieldDegree_pow (ResidueField O) (ResidueField.map (loop f y hf)) (Q := Q)
  · intro a
    obtain ⟨a, rfl⟩ := residue_surjective a
    rw [ResidueField.map_residue, ← map_pow, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
    exact (Ideal.span_singleton_le_iff_mem _).mpr hm (hpow a)
  · intro a
    obtain ⟨a, rfl⟩ := residue_surjective a
    change ResidueField.map (loop f y hf) (ResidueField.map (stalkBase π y) (residue O a)) =
      ResidueField.map (stalkBase π y) (residue O a)
    rw [ResidueField.map_residue, ResidueField.map_residue, hfix]

#print axioms degree_eq_residue
#print axioms degree_eq
end TorsionFields.Geometry.VerticalDegree
