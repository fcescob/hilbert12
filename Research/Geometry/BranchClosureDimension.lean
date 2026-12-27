import Research.Geometry.BranchClosure
import Research.Geometry.VerticalDegreeGeneric

/-! Relative dimension of a horizontal point closure, and strict dimension drop. -/
noncomputable section
namespace TorsionFields.Geometry.VerticalBranch
open AlgebraicGeometry CategoryTheory IsLocalRing PrimeSpectrum TopologicalSpace
open Disk VerticalDegree

section Algebra
open Algebra MvPolynomial

variable {O D k : Type} [CommRing O] [IsDomain O] [CommRing D] [IsDomain D]
  [Algebra O D] [EssFiniteType O D] [Field k]

private lemma trdeg_finite [FaithfulSMul O D] : trdeg O D < Cardinal.aleph0 := by
  obtain ⟨B, M, hB, hloc⟩ := (essFiniteType_iff_exists_subalgebra O D).mp inferInstance
  have : FaithfulSMul O B := (faithfulSMul_iff_algebraMap_injective _ _).mpr fun _ _ h ↦
    FaithfulSMul.algebraMap_injective O D (congrArg Subtype.val h)
  rw [← trdeg_add_eq O B, trdeg_eq_zero_iff.mpr (IsLocalization.isAlgebraic D M), add_zero]
  exact trdeg_lt_aleph0_of_finiteType

/-- A nonzero element of the kernel is transcendental over the polynomial ring
on lifts of a transcendence basis: otherwise it divides a nonzero polynomial. -/
private lemma trdeg_lt_of_quotient (q : D →+* k) (hs : Function.Surjective q)
    (hi : Function.Injective (q.comp (algebraMap O D))) {t : D} (ht : t ≠ 0) (htq : q t = 0) :
    let := (q.comp (algebraMap O D)).toAlgebra
    (trdeg O k).toNat < (trdeg O D).toNat := by
  let := (q.comp (algebraMap O D)).toAlgebra
  have : FaithfulSMul O k := (faithfulSMul_iff_algebraMap_injective _ _).mpr hi
  have : FaithfulSMul O D := (faithfulSMul_iff_algebraMap_injective _ _).mpr fun _ _ h ↦
    hi (congrArg q h)
  obtain ⟨s, hs'⟩ := exists_isTranscendenceBasis O k
  choose a ha using fun i : s ↦ hs i.val
  let R := MvPolynomial s O
  let g : R →+* D := (aeval a : R →ₐ[O] D).toRingHom
  have he : q.comp g = (aeval ((↑) : s → k) : R →ₐ[O] k).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [g, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_C]
      rfl
    · intro i
      simp only [g, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_X, ha]
  have hj : Function.Injective (q.comp g) := by rw [he]; exact hs'.1
  let : Algebra R D := g.toAlgebra
  have : FaithfulSMul R D := (faithfulSMul_iff_algebraMap_injective _ _).mpr fun _ _ h ↦
    hj (congrArg q h)
  have : IsScalarTower O R D := .of_algebraMap_eq fun r ↦ (aeval_C a r).symm
  have hn : trdeg R D ≠ 0 := by
    intro hz
    have := trdeg_eq_zero_iff.mp hz
    obtain ⟨r, hr, u, hu⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := R) t).exists_nonzero_dvd
      (mem_nonZeroDivisors_of_ne_zero ht)
    apply hr
    apply hj
    change q (algebraMap R D r) = _
    rw [hu, map_mul, htq, zero_mul, map_zero]
  have hfin : trdeg O D < Cardinal.aleph0 := trdeg_finite
  rw [← trdeg_add_eq O R, Cardinal.add_lt_aleph0_iff] at hfin
  have hR : trdeg O R = trdeg O k := by
    rw [← hs'.cardinalMk_eq_trdeg]
    exact MvPolynomial.trdeg_of_isDomain.trans (Cardinal.lift_id _)
  change (trdeg O k).toNat < (trdeg O D).toNat
  rw [← trdeg_add_eq O R (A := D), Cardinal.toNat_add hfin.1 hfin.2, hR]
  exact Nat.lt_add_of_pos_right (Cardinal.toNat_pos.mpr ⟨hn, hfin.2⟩)

end Algebra

variable {X Y : Scheme.{0}} {O : Type} [CommRing O]

/-- The actual map from the base ring to the residue field, also at nonclosed points. -/
def pointBase (π : X ⟶ Spec (CommRingCat.of O)) (x : X) : O →+* X.residueField x :=
  (X.residue x).hom.comp (stalkBase π x)

def pointTrdeg (π : X ⟶ Spec (CommRingCat.of O)) (x : X) : ℕ :=
  let := (pointBase π x).toAlgebra
  (Algebra.trdeg O (X.residueField x)).toNat

theorem pointBase_comp (i : X ⟶ Y) (π : Y ⟶ Spec (CommRingCat.of O)) (x : X) :
    pointBase (i ≫ π) x = (i.residueFieldMap x).hom.comp (pointBase π (i x)) := by
  have h : stalkBase (i ≫ π) x = (i.stalkMap x).hom.comp (stalkBase π (i x)) := by
    rw [stalkBase_eq, stalkBase_eq, Scheme.Hom.stalkMap_comp]
    rfl
  rw [pointBase, pointBase, h]
  exact RingHom.ext fun a ↦ (ConcreteCategory.congr_hom (Scheme.residue_residueFieldMap i x)
    (stalkBase π (i x) a)).symm

theorem pointTrdeg_comp (i : X ⟶ Y) [SurjectiveOnStalks i]
    (π : Y ⟶ Spec (CommRingCat.of O)) (x : X) :
    pointTrdeg (i ≫ π) x = pointTrdeg π (i x) := by
  let := (pointBase (i ≫ π) x).toAlgebra
  let := (pointBase π (i x)).toAlgebra
  let e : Y.residueField (i x) →ₐ[O] X.residueField x :=
    ⟨(i.residueFieldMap x).hom, fun r ↦ (RingHom.congr_fun (pointBase_comp i π x) r).symm⟩
  let E := AlgEquiv.ofBijective e ⟨e.injective, residueFieldMap_surjective i x⟩
  exact congrArg Cardinal.toNat E.trdeg_eq.symm

section Domain
variable [IsDomain O]

theorem pointBase_injective {π : X ⟶ Spec (CommRingCat.of O)} {x : X}
    (hx : π x = (⊥ : PrimeSpectrum O)) : Function.Injective (pointBase π x) := by
  rw [RingHom.injective_iff_ker_eq_bot]
  have h := congrArg PrimeSpectrum.asIdeal ((comap_stalkBase π x).trans hx)
  rw [PrimeSpectrum.asIdeal_bot] at h
  apply bot_unique
  intro a ha
  exact h.le ((residue_eq_zero_iff (stalkBase π x a)).mp (RingHom.mem_ker.mp ha))

variable [IsIntegral X]

/-- Changing from the fraction field to the base and from the function field to
any stalk does not change transcendence degree, since both localizations are algebraic. -/
theorem genericDimension_eq_stalkTrdeg (π : X ⟶ Spec (CommRingCat.of O)) [Flat π] (x : X) :
    genericDimension π =
      let := (stalkBase π x).toAlgebra
      (Algebra.trdeg O (X.presheaf.stalk x)).toNat := by
  let K := FractionRing O
  let D := X.presheaf.stalk x
  let L := X.functionField
  let := (stalkBase π x).toAlgebra
  let := (stalkBase π (genericPoint X)).toAlgebra
  let j : K →+* L := IsFractionRing.lift (stalkBase_injective π (genericPoint X))
  let := j.toAlgebra
  have : FaithfulSMul O D := (faithfulSMul_iff_algebraMap_injective _ _).mpr (stalkBase_injective π x)
  have : IsScalarTower O D L := .of_algebraMap_eq' (stalkBase_generic π x)
  have : IsScalarTower O K L := .of_algebraMap_eq fun a ↦
    (IsFractionRing.lift_algebraMap (stalkBase_injective π (genericPoint X)) a).symm
  have h := (trdeg_add_eq O K (A := L)).trans (trdeg_add_eq O D (A := L)).symm
  rw [trdeg_eq_zero_iff.mpr (IsLocalization.isAlgebraic K (nonZeroDivisors O)),
    trdeg_eq_zero_iff.mpr (IsLocalization.isAlgebraic L (nonZeroDivisors D)), zero_add, add_zero] at h
  exact congrArg Cardinal.toNat h

theorem genericDimension_eq_pointTrdeg (π : X ⟶ Spec (CommRingCat.of O)) [Flat π] :
    genericDimension π = pointTrdeg π (genericPoint X) := by
  let x := genericPoint X
  let := (stalkBase π x).toAlgebra
  let := (pointBase π x).toAlgebra
  let e : X.functionField →ₐ[O] X.residueField x := ⟨(X.residue x).hom, fun _ ↦ rfl⟩
  let E := AlgEquiv.ofBijective e ⟨e.injective, X.residue_surjective x⟩
  exact (genericDimension_eq_stalkTrdeg π x).trans (congrArg Cardinal.toNat E.trdeg_eq)

omit [IsIntegral X] in
/-- For a horizontal point, use `pointClosure_flat π x hx` as the flatness instance. -/
theorem genericDimension_pointClosure (π : X ⟶ Spec (CommRingCat.of O)) (x : X)
    [Flat (pointClosureπ π x)] : genericDimension (pointClosureπ π x) = pointTrdeg π x := by
  rw [genericDimension_eq_pointTrdeg, pointClosureπ, pointTrdeg_comp, pointClosureι_generic]

private lemma stalk_maximalIdeal_ne_bot {x : X} (hne : x ≠ genericPoint X) :
    maximalIdeal (X.presheaf.stalk x) ≠ ⊥ := by
  intro h
  obtain ⟨z, hz⟩ : genericPoint X ∈ Set.range (X.fromSpecStalk x) := by
    rw [Scheme.range_fromSpecStalk]
    exact (genericPoint_spec X).specializes trivial
  have he : z = closedPoint (X.presheaf.stalk x) := by
    apply PrimeSpectrum.ext
    refine le_antisymm (le_maximalIdeal z.isPrime.ne_top) ?_
    change maximalIdeal (X.presheaf.stalk x) ≤ _
    rw [h]
    exact bot_le
  rw [he, Scheme.fromSpecStalk_closedPoint] at hz
  exact hne hz

theorem pointTrdeg_lt_genericDimension (π : X ⟶ Spec (CommRingCat.of O)) [Flat π]
    [LocallyOfFiniteType π] (x : X) (hx : π x = (⊥ : PrimeSpectrum O)) (hne : x ≠ genericPoint X) :
    pointTrdeg π x < genericDimension π := by
  let := (stalkBase π x).toAlgebra
  have : Algebra.EssFiniteType O (X.presheaf.stalk x) := stalkBase_essFiniteType π x
  obtain ⟨t, ht, ht0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (stalk_maximalIdeal_ne_bot hne)
  rw [genericDimension_eq_stalkTrdeg π x]
  exact trdeg_lt_of_quotient (O := O) (X.residue x).hom (X.residue_surjective x)
    (pointBase_injective hx) ht0 ((residue_eq_zero_iff _).mpr ht)

end Domain

theorem genericDimension_pointClosure_lt [IsIntegral X] [IsDedekindDomain O]
    (π : X ⟶ Spec (CommRingCat.of O)) [Flat π] [LocallyOfFiniteType π]
    (x : X) (hx : π x = (⊥ : PrimeSpectrum O)) (hne : x ≠ genericPoint X) :
    letI := pointClosure_flat π x hx
    genericDimension (pointClosureπ π x) < genericDimension π := by
  have := pointClosure_flat π x hx
  rw [genericDimension_pointClosure]
  exact pointTrdeg_lt_genericDimension π x hx hne

#print axioms pointBase_injective
#print axioms genericDimension_eq_stalkTrdeg
#print axioms genericDimension_pointClosure
#print axioms pointTrdeg_lt_genericDimension
#print axioms genericDimension_pointClosure_lt
end TorsionFields.Geometry.VerticalBranch
