import Research.Geometry.SliceBase
import Research.Geometry.LowerEigenLimitBase
import Research.Geometry.TransientLocusSupport

/-! Sections through a horizontal slice at an arbitrary finite place. -/
noncomputable section
namespace TorsionFields.Geometry.Model
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing NumberField
open ReturnComparison VerticalBranch

variable {K D : Type} [Field K] [NumberField K] [Field D] [Algebra K D]
  (Y : Model K) {x : Y.genericFiber}

lemma arithmeticPoint_supportPoint (P : Y.Pt D) :
    Y.arithmeticPoint (Y.supportPoint P) = Y.tangentPoint P :=
  congrArg (fun s : Spec (.of D) ⟶ Y.X => s (closedPoint D)) (Y.genericPoint_fst P)

/-- The arithmetic support is unchanged when passing to the generic point
of a section over a valuation ring with the specified coefficient embedding. -/
lemma section_generic_tangentPoint {O F : Type} [CommRing O] [IsDomain O] [Field F]
    [Algebra O F] [IsFractionRing O F] (P : Y.Pt D) (e : D →+* F)
    {t : Spec (.of O) ⟶ Y.X} (ht : sp (algebraMap O F) ≫ t = sp e ≫ P.val) :
    t (⊥ : PrimeSpectrum O) = Y.tangentPoint P := by
  have h := congrArg (fun s : Spec (.of F) ⟶ Y.X => s (⊥ : PrimeSpectrum F)) ht
  change t (sp (algebraMap O F) (⊥ : PrimeSpectrum F)) = P.val (sp e (⊥ : PrimeSpectrum F)) at h
  have hb : sp (algebraMap O F) (⊥ : PrimeSpectrum F) = (⊥ : PrimeSpectrum O) :=
    PrimeSpectrum.ext ((RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective O F))
  rwa [hb, Subsingleton.elim (sp e (⊥ : PrimeSpectrum F)) (closedPoint D)] at h

/-- A reduced integral section factors through the pulled-back closed slice
as soon as its generic image specializes from the arithmetic support of `x`. -/
private lemma lift_section_to_slice {O : Type} [CommRing O] [IsDomain O]
    {g : Spec (.of O) ⟶ Base K} (s : Spec (.of O) ⟶ pullback Y.π g)
    (hs : Y.arithmeticPoint x ⤳ (s ≫ pullback.fst Y.π g) (⊥ : PrimeSpectrum O)) :
    ∃ z : Spec (.of O) ⟶ Y.sliceFiber g x, z ≫ Y.sliceInclusion g x = s := by
  apply StableClosure.exists_lift
  have hr := Scheme.image_preimage_eq_of_isPullback (Y.sliceInclusion_square g x) Set.univ
  rw [Set.preimage_univ, Set.image_univ, Set.image_univ, sliceEmb, range_pointClosureι] at hr
  rw [hr]
  refine Set.range_subset_iff.mpr fun p => specializes_iff_mem_closure.mp ?_
  exact hs.trans (((PrimeSpectrum.le_iff_specializes (⊥ : PrimeSpectrum O) p).mp bot_le).map
    (s ≫ pullback.fst Y.π g).continuous)

variable [NumberField D] (P : Y.Pt D) (w : Place D)
local notation "O" => (w.adicCompletionIntegers D : Type)
local notation "F" => w.adicCompletion D
local notation "g" => completionBase (K := K) w

lemma slice_section_generic {z : Spec (.of O) ⟶ Y.sliceFiber g x}
    (hZ : sp (algebraMap O F) ≫ z ≫ Y.sliceInclusion g x ≫ pullback.fst Y.π g =
      sp (algebraMap D F) ≫ P.val) :
    Y.sliceEmb x (pullback.fst (Y.sliceBase x) g (z (⊥ : PrimeSpectrum O))) = Y.tangentPoint P := by
  rw [Y.sliceInclusion_fst] at hZ
  exact Y.section_generic_tangentPoint P (algebraMap D F) hZ

/-- One section of the slice works for every returning ideal which preserves
the slice. No unramifiedness or regularity of its reduction is required. -/
theorem exists_slice_section [IsProper Y.π] (hP : Y.supportPoint P ∈ closure {x}) :
    ∃ z : Spec (.of O) ⟶ Y.sliceFiber g x,
      z ≫ Y.sliceInclusion g x ≫ pullback.snd Y.π g = 𝟙 _ ∧
      sp (algebraMap O F) ≫ z ≫ Y.sliceInclusion g x ≫ pullback.fst Y.π g =
        sp (algebraMap D F) ≫ P.val ∧
      ∀ a (ha : Y.genericEnd a x = x), Y.act a P = P → z ≫ Y.sliceMap g ha = z := by
  obtain ⟨s, hs, hgen, hret⟩ := Y.exists_completion_section P w
  have he : Y.arithmeticPoint x ⤳ (s ≫ pullback.fst Y.π g) (⊥ : PrimeSpectrum O) := by
    rw [Y.section_generic_tangentPoint P (algebraMap D F) hgen, ← Y.arithmeticPoint_supportPoint]
    exact (specializes_iff_mem_closure.mpr hP).map (pullback.fst Y.π (genericMap K K)).continuous
  obtain ⟨z, hz⟩ := Y.lift_section_to_slice s he
  refine ⟨z, ?_, ?_, fun a ha hp => ?_⟩
  · rwa [← Category.assoc, hz]
  · rw [← Category.assoc z, hz]
    exact hgen
  · rw [← cancel_mono (Y.sliceInclusion g x), Category.assoc, Y.sliceMap_inclusion,
      ← Category.assoc, hz]
    exact hret a (by rw [← Y.change_act, hp])

#print axioms supportPoint_change
#print axioms arithmeticPoint_supportPoint
#print axioms slice_section_generic
#print axioms exists_slice_section
end TorsionFields.Geometry.Model
