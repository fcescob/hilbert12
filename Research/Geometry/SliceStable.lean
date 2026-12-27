import Research.Geometry.SliceBase
import Research.Geometry.SliceReduced

/-! The target of the stable ideal on a transient subvariety is itself a
closed slice of the stable system, with the same restricted endomorphisms.
No equivariance at ideals moving the subvariety is required. -/
noncomputable section
namespace TorsionFields.Geometry.Model
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Filter
open scoped Classical
set_option maxHeartbeats 600000

variable {K : Type} [Field K] [NumberField K] (Y : Model K) {x y : Y.genericFiber} {a b : Id K}

theorem genericEnd_fixed_image (h : Y.genericEnd a x = x) (hb : Y.genericEnd b x = y) :
    Y.genericEnd a y = y := by
  subst y
  rw [← Scheme.Hom.comp_apply,← Y.genericEnd_mul,mul_comm,Y.genericEnd_mul,Scheme.Hom.comp_apply,h]

lemma eventually_genericEnd_fixed {u : IdeleGroup K} (M : MovingIdeals u)
    (hx : ∀ᶠ v : Place K in cofinite, Y.genericEnd (primeId v) x = x) :
    ∀ᶠ n in atTop, Y.genericEnd (M.a n) x = x := by
  refine M.eventually_of_primes (fun a => Y.genericEnd a x = x) ?_ ?_ hx
  · rw [Y.genericEnd_one]; rfl
  · intro a b ha hb
    rw [Y.genericEnd_mul,Scheme.Hom.comp_apply,ha,hb]

variable [IsProper Y.π] {T : Scheme.{0}} (g : T ⟶ Base K)

/-- A factorization on the entire local model. Surjectivity of the stable
arrow on the slice gives the set-theoretic inclusion, and the reduced
source gives the scheme-theoretic inclusion. -/
theorem exists_slice_into_stable (h : Y.genericEnd Y.stableIdeal x = y)
    [IsReduced (Y.sliceFiber g y)] :
    ∃ j : Y.sliceFiber g y ⟶ pullback Y.stableSubsystem.model.π g, IsClosedImmersion j ∧
      j ≫ Y.stableSubsystem.baseMap g = Y.sliceInclusion g y ∧
      j ≫ pullback.snd Y.stableSubsystem.model.π g = pullback.snd (Y.sliceBase y) g ∧
      ∀ (a : Id K) (ha : Y.genericEnd a y = y),
        Y.sliceMap g ha ≫ j = j ≫ Y.stableSubsystem.model.baseEnd g a := by
  have hr : Set.range (Y.sliceInclusion g y) ⊆ Set.range (Y.stableSubsystem.baseMap g) := by
    rw [stableSubsystem,Y.imageSubsystem_range_baseMap]
    rintro _ ⟨t,rfl⟩
    obtain ⟨s,rfl⟩ := (Y.sliceMap g h).surjective t
    exact ⟨Y.sliceInclusion g x s,congrArg (fun m : Y.sliceFiber g x ⟶ pullback Y.π g => m s)
      (Y.sliceMap_inclusion g h).symm⟩
  obtain ⟨j,hj⟩ := StableClosure.exists_lift _ _ hr
  have : IsClosedImmersion (j ≫ Y.stableSubsystem.baseMap g) := by rw [hj]; infer_instance
  refine ⟨j,.of_comp j (Y.stableSubsystem.baseMap g),hj,?_,?_⟩
  · rw [← Y.stableSubsystem.baseMap_snd g,← Category.assoc,hj,Y.sliceInclusion_snd]
  · intro a ha
    rw [← cancel_mono (Y.stableSubsystem.baseMap g),Category.assoc,hj,Y.sliceMap_inclusion,
      Category.assoc,Y.stableSubsystem.baseMap_equivariant,← Category.assoc j,hj]

omit [IsProper Y.π] in
/-- The arithmetic support of a fixed point on the source determines the
underlying fixed point on the image slice, even in a ramified extension. -/
lemma sliceArrow_fixed_of_support (ha : Y.genericEnd a x = x) {t : Y.slice x}
    {u : Y.genericFiber} (ht : Y.sliceEmb x t = Y.arithmeticPoint u) (hu : Y.genericEnd a u = u) :
    Y.sliceArrow ha t = t := by
  apply (Y.sliceEmb x).isEmbedding.injective
  rw [← Scheme.Hom.comp_apply,Y.sliceArrow_emb,Scheme.Hom.comp_apply,ht,Y.arithmeticPoint_map hu]

#print axioms exists_slice_into_stable
#print axioms eventually_genericEnd_fixed
#print axioms sliceArrow_fixed_of_support
end TorsionFields.Geometry.Model
