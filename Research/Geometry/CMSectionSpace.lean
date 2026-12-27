import Research.Geometry.CMEffective
import Lib.General.Geometry.EffectiveProjectiveTwist
import Lib.Shimura.WeakNeron.ProperTorsion.GenericSections
import Lib.Shimura.WeakNeron.TorsionDegree.ProperSections

/-! Global sections on a proper integral variety, read in a frame at its generic point. -/
noncomputable section
namespace TorsionFields.Geometry.CMModel
open AlgebraicGeometry CategoryTheory New
open New.WeakNeron.ProperTorsion.GenericDegree New.WeakNeron.TorsionDegree

variable {k : Type} [Field k] {A : Over (Spec (.of k))} [IsIntegral A.left]
  {ι : Type} (M : LineBundle A.left ι)

local notation "η" => genericPoint A.left
local notation "pη" => A.left.fromSpecStalk η

/-- Read a section in the chosen frame, using the structural map on the function field. -/
def genericReading (i : ι) :
    letI := (baseMap A).toAlgebra
    M.H0 k →ₗ[k] A.left.functionField := by
  letI := (baseMap A).toAlgebra
  refine { toFun := fun s ↦ s.val i _ pη, map_add' := fun _ _ ↦ rfl, map_smul' := ?_ }
  intro c s
  change (Spec.preimage (pη ≫ A.hom)).hom c * s.val i _ pη = baseMap A c * s.val i _ pη
  rw [generic_over, Spec.preimage_map]
  rfl

/-- A single frame at the generic point detects equality of global sections. -/
theorem genericReading_injective {i : ι} (hi : LandsIn pη (M.opens i)) :
    Function.Injective (genericReading M i) := by
  intro s t h
  change s.val i _ pη = t.val i _ pη at h
  apply Subtype.ext
  funext j B z
  by_cases hz : LandsIn z (M.opens j)
  · apply Variety.eq_of_agree_at_generic (s.2.1.1 j) (t.2.1.1 j) _ hz
    intro hj
    rw [s.2.1.2 j i _ _ hj hi, t.2.1.2 j i _ _ hj hi, h]
  · exact (s.2.2 _ _ _ hz).trans (t.2.2 _ _ _ hz).symm

theorem genericReading_ne_zero {i : ι} (hi : LandsIn pη (M.opens i))
    {s : M.H0 k} (hs : s ≠ 0) : s.val i _ pη ≠ 0 :=
  (genericReading_injective M hi).ne hs

/-- Any affine neighbourhood of the generic point gives a finite tuple of field generators.
No smoothness or dimension calculation is needed. -/
private theorem exists_coordinate_tuple (A : Over (Spec (.of k))) [IsIntegral A.left]
    [LocallyOfFiniteType A.hom] :
    letI := (baseMap A).toAlgebra
    ∃ (m : ℕ) (r : Fin m → A.left.functionField),
      IsFractionRing (MvPolynomial.aeval r : MvPolynomial (Fin m) k →ₐ[k] A.left.functionField).range
        A.left.functionField := by
  let := (baseMap A).toAlgebra
  obtain ⟨U,hU,hu,-⟩ := exists_isAffineOpen_mem_and_subset (X := A.left)
    (U := ⊤) (x := genericPoint A.left) trivial
  have : Nonempty U := ⟨⟨_,hu⟩⟩
  let α := Spec.preimage (hU.fromSpec ≫ A.hom)
  let := α.hom.toAlgebra
  have hft : Algebra.FiniteType k Γ(A.left,U) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (φ := α)).mp (by
      rw [Spec.map_preimage]; infer_instance)
  have : IsScalarTower k Γ(A.left,U) A.left.functionField :=
    IsScalarTower.of_algebraMap_eq' congr($(chart_comp A hU hu).hom)
  have := functionField_isFractionRing_of_isAffineOpen A.left U hU
  let u := IsScalarTower.toAlgHom k Γ(A.left,U) A.left.functionField
  obtain ⟨m,f,hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp hft
  let r (i : Fin m) := (u.comp f) (MvPolynomial.X i)
  have hr : MvPolynomial.aeval r = u.comp f := by ext i; simp [r]
  have htop : f.range = ⊤ := by ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ hf x⟩
  refine ⟨m,r,?_⟩
  rw [hr, AlgHom.range_comp, htop, Algebra.map_top]
  have hu' : Function.Injective u := IsFractionRing.injective Γ(A.left,U) A.left.functionField
  let e := AlgEquiv.ofBijective u.rangeRestrict
    ⟨fun _ _ h ↦ hu' (congrArg Subtype.val h), u.rangeRestrict_surjective⟩
  exact IsFractionRing.of_ringEquiv_left e.symm.toRingEquiv
    (fun b ↦ congrArg Subtype.val (e.apply_symm_apply b).symm)

/-- Global sections of any line bundle on a proper integral variety over a perfect field
form a finite-dimensional vector space. Neither the line bundle nor the variety needs a
projective embedding, and the original trivializing cover can be infinite. -/
theorem finite_H0 [PerfectField k] [IsProper A.hom] : Module.Finite k (M.H0 k) := by
  let := (baseMap A).toAlgebra
  have : CompactSpace A.left := QuasiCompact.compactSpace_of_compactSpace A.hom
  obtain ⟨m,r,hfrac⟩ := exists_coordinate_tuple A
  obtain ⟨i,hi⟩ := exists_landsIn_of_isOpenCover M.isOpenCover pη
  obtain ⟨F,hF⟩ := M.isOpenCover.exists_finite_of_compactSpace
  let u (j : F) : A.left.functionField := M.transition j.val i _ pη
  obtain ⟨a,b,c,d,hc,hd,hdeg⟩ := exists_proper_degree_bound A.hom pη (generic_over A) r u
  specialize hdeg 1
  simp only [pow_one, mul_one] at hdeg
  have hmem (s : M.H0 k) : c * d * genericReading M i s ∈ coordinateSpace k r (a + b) := by
    apply hdeg
    intro V l _
    obtain ⟨j,hj⟩ := exists_landsIn_of_isOpenCover hF l
    have hj' : LandsIn pη (M.opens j.val) :=
      PointFn.landsIn_fromSpecStalk (RationalUnits.genericPoint_mem (landsIn_iff_mem.mp hj))
    exact ⟨j, M.opens j.val, s.val j.val, (M.isUnit_transition hj' hi).ne_zero, hj, hj',
      s.2.1.1 j.val, s.2.1.2 j.val i _ _ hj' hi⟩
  let ev := ((LinearMap.mulLeft k (c * d)).comp (genericReading M i)).codRestrict
    (coordinateSpace k r (a + b)) hmem
  apply Module.Finite.of_injective ev
  intro s t h
  exact genericReading_injective M hi (mul_left_cancel₀ (mul_ne_zero hc hd) (congrArg Subtype.val h))

end TorsionFields.Geometry.CMModel
