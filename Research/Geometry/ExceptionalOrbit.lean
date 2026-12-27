import Mathlib.Topology.Sober
import Mathlib.Topology.NoetherianSpace
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Data.Set.Card

/-! Inverse orbits on a Noetherian space. The only fiber condition needed for the
component argument is incomparability of points in a fiber. -/
namespace TorsionFields.Geometry.ExceptionalOrbit
open TopologicalSpace Function

variable {X : Type*} {f : X → X} {S : Set X}

/-- All iterated preimages, including the point itself. -/
def inverseOrbit (f : X → X) (x : X) : Set X := ⋃ n : ℕ, (f^[n]) ⁻¹' {x}

lemma mem_inverseOrbit {x y : X} : y ∈ inverseOrbit f x ↔ ∃ n : ℕ, f^[n] y = x :=
  Set.mem_iUnion

variable [TopologicalSpace X]

def exceptional (f : X → X) : Set X := {x | ¬ Dense (inverseOrbit f x)}

lemma dense_map {h : X → X} (hc : Continuous h) (hs : Surjective h) (comm : Function.Commute h f)
    {x : X} (hx : Dense (inverseOrbit f x)) : Dense (inverseOrbit f (h x)) := by
  refine (hs.denseRange.dense_image hc hx).mono ?_
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨n, e⟩ := mem_inverseOrbit.mp hy
  exact mem_inverseOrbit.mpr ⟨n, (comm.iterate_right n y).symm.trans (congrArg h e)⟩

section Invariance
variable [NoetherianSpace X]

/-- In a descending chain of iterated preimages, any equality cancels back
    to equality at the first step. -/
theorem preimage_eq_of_subset (hc : Continuous f) (hs : Surjective f) (hS : IsClosed S)
    (h : f ⁻¹' S ⊆ S) : f ⁻¹' S = S := by
  let p (T : Closeds X) : Closeds X := ⟨f ⁻¹' (T : Set X), T.2.preimage hc⟩
  suffices ∀ T : Closeds X, p T ≤ T → p T = T from
    congrArg (fun T : Closeds X ↦ (T : Set X)) (this ⟨S, hS⟩ h)
  intro T
  have hw : WellFounded ((· < ·) : Closeds X → Closeds X → Prop) := wellFounded_lt
  induction T using hw.induction with
  | h T ih =>
    intro hT
    rcases hT.eq_or_lt with he | hl
    · exact he
    · have he := ih (p T) hl (Set.preimage_mono (f := f) (show (p T : Set X) ⊆ T from hT))
      exact Closeds.ext (hs.preimage_injective (congrArg (fun R : Closeds X ↦ (R : Set X)) he))

theorem preimage_closure_inverseOrbit (hc : Continuous f) (hs : Surjective f)
    (ho : IsOpenMap f) (x : X) :
    f ⁻¹' closure (inverseOrbit f x) = closure (inverseOrbit f x) := by
  apply preimage_eq_of_subset hc hs isClosed_closure
  refine ho.preimage_closure_subset_closure_preimage.trans (closure_mono ?_)
  intro y hy
  obtain ⟨n, hn⟩ := mem_inverseOrbit.mp (show f y ∈ inverseOrbit f x from hy)
  exact mem_inverseOrbit.mpr ⟨n + 1, hn⟩

/-- Closedness of the exceptional locus suffices for invariance under the
    whole continuous surjective centralizer. -/
theorem preimage_exceptional (he : IsClosed (exceptional f)) {h : X → X}
    (hc : Continuous h) (hs : Surjective h) (comm : Function.Commute h f) :
    h ⁻¹' exceptional f = exceptional f :=
  preimage_eq_of_subset hc hs he fun _ hx hd ↦ hx (dense_map hc hs comm hd)

end Invariance

/-- Generic points of the irreducible components of `S`, viewed in `X`. -/
def componentPoints (S : Set X) : Set X := Subtype.val '' genericPoints S

lemma componentPoints_subset : componentPoints S ⊆ S := by
  rintro _ ⟨x, _, rfl⟩
  exact x.property

lemma exists_componentPoint [QuasiSober X] (hS : IsClosed S) {x : X} (hx : x ∈ S) :
    ∃ η ∈ componentPoints S, η ⤳ x := by
  let := hS.isClosedEmbedding_subtypeVal.quasiSober
  let y : S := ⟨x, hx⟩
  let C : irreducibleComponents S := ⟨_, irreducibleComponent_mem_irreducibleComponents y⟩
  exact ⟨_, ⟨_, (genericPoints.ofComponent C).property, rfl⟩,
    ((genericPoints.isGenericPoint_ofComponent C).specializes mem_irreducibleComponent).map
      continuous_subtype_val⟩

private lemma eq_of_specializes_componentPoint [T0Space X] {x η : X} (hx : x ∈ S)
    (hη : η ∈ componentPoints S) (h : x ⤳ η) : x = η := by
  obtain ⟨z, hz, rfl⟩ := hη
  let y : S := ⟨x, hx⟩
  have he := ((subtype_specializes_iff y z).mpr h).closure_subset
  change closure {z} ∈ irreducibleComponents S at hz
  have hy : IsGenericPoint z (closure {y}) :=
    Set.Subset.antisymm he (hz.2 isIrreducible_singleton.closure he)
  exact congrArg Subtype.val (isGenericPoint_closure.eq hy)

private lemma bijOn_of_surjOn {Y : Type*} {A : Set Y} {g : Y → Y}
    (hA : A.Finite) (h : Set.SurjOn g A A) : Set.BijOn g A A := by
  have he := hA.eq_of_subset_of_encard_le h (Set.encard_image_le _ _)
  exact (hA.surjOn_iff_bijOn_of_mapsTo (Set.mapsTo_iff_image_subset.mpr he.ge)).mp h

variable [NoetherianSpace X] [QuasiSober X] [T0Space X]

section Components
variable (hc : Continuous f) (hs : Surjective f)
  (hi : ∀ ⦃x y : X⦄, x ⤳ y → f x = f y → x = y)
  (hS : IsClosed S) (h : f ⁻¹' S ⊆ S)
include hc hs hi hS h

/-- Every inverse point of a component generic point is itself generic:
    generalizing it inside `S` would stay in the same fiber. -/
theorem preimage_componentPoints_subset : f ⁻¹' componentPoints S ⊆ componentPoints S := by
  have he := preimage_eq_of_subset hc hs hS h
  intro x hx
  change f x ∈ componentPoints S at hx
  obtain ⟨η, hη, hηx⟩ := exists_componentPoint hS (h (show f x ∈ S from componentPoints_subset hx))
  have hηS : f η ∈ S := he.ge (componentPoints_subset hη)
  have e := eq_of_specializes_componentPoint hηS hx (hηx.map hc)
  exact hi hηx e ▸ hη

theorem permutes_componentPoints : Set.BijOn f (componentPoints S) (componentPoints S) := by
  apply bijOn_of_surjOn ((genericPoints.finite NoetherianSpace.finite_irreducibleComponents).image _)
  intro η hη
  obtain ⟨x, rfl⟩ := hs η
  exact ⟨x, preimage_componentPoints_subset hc hs hi hS h hη, rfl⟩

/-- Every power permutes the irreducible components by direct image. -/
theorem permutes_components (hcl : IsClosedMap f) (n : ℕ) :
    Set.BijOn (Set.image (f^[n])) (Set.image (Subtype.val : S → X) '' irreducibleComponents S)
      (Set.image (Subtype.val : S → X) '' irreducibleComponents S) := by
  let := hS.isClosedEmbedding_subtypeVal.quasiSober
  rw [Set.image_iterate_eq]
  apply Set.BijOn.iterate
  apply bijOn_of_surjOn (NoetherianSpace.finite_irreducibleComponents.image _)
  rintro _ ⟨C, hC, rfl⟩
  let D : irreducibleComponents S := ⟨C, hC⟩
  let z := genericPoints.ofComponent D
  have he : closure {z.val.val} = Subtype.val '' C := by
    rw [← Set.image_singleton, hS.isClosedEmbedding_subtypeVal.closure_image_eq]
    exact congrArg (Set.image Subtype.val) (genericPoints.isGenericPoint_ofComponent D).def
  obtain ⟨_, ⟨y, hy, rfl⟩, ey⟩ := (permutes_componentPoints hc hs hi hS h).surjOn
    (show z.val.val ∈ componentPoints S from ⟨_, z.property, rfl⟩)
  refine ⟨_, ⟨closure {y}, hy, rfl⟩, ?_⟩
  rw [← hS.isClosedEmbedding_subtypeVal.closure_image_eq, Set.image_singleton,
    ← hcl.closure_image_eq_of_continuous hc, Set.image_singleton, ey, he]

/-- A single positive power has singleton ambient fibers at all component
    generic points, not just fixed points on the restricted subspace. -/
theorem singleton_fibers_componentPoints :
    ∃ n : ℕ, 0 < n ∧ ∀ η ∈ componentPoints S, (f^[n]) ⁻¹' {η} = {η} := by
  have hp := permutes_componentPoints hc hs hi hS h
  have hfin : (componentPoints S).Finite :=
    (genericPoints.finite NoetherianSpace.finite_irreducibleComponents).image _
  let := hfin.fintype
  let g : componentPoints S → componentPoints S := hp.mapsTo.restrict _ _ _
  let n := (Fintype.card (componentPoints S)).factorial
  have hgn : g^[n] = id := injective_iff_iterate_factorial_card_eq_id.mp hp.bijective.1
  have hg : Semiconj Subtype.val g f := fun _ ↦ rfl
  have hfix (x : X) (hx : x ∈ componentPoints S) : f^[n] x = x := by
    have e := hg.iterate_right n ⟨x, hx⟩
    rw [hgn] at e
    exact e.symm
  have hinv : IsFixedPt (Set.preimage f) (componentPoints S) := by
    refine Set.Subset.antisymm (preimage_componentPoints_subset hc hs hi hS h) ?_
    exact fun _ hx ↦ hp.mapsTo hx
  refine ⟨n, Nat.factorial_pos _, fun η hη ↦ Set.ext fun x ↦ ?_⟩
  change f^[n] x = η ↔ x = η
  constructor
  · intro e
    have hx := (hinv.preimage_iterate n).le (show f^[n] x ∈ componentPoints S by rwa [e])
    exact (hfix x hx).symm.trans e
  · rintro rfl
    exact hfix x hη

end Components

variable [IrreducibleSpace X] {U : Set X} (hc : Continuous f) (hs : Surjective f)
  (ho : IsOpenMap f) (hi : ∀ ⦃x y : X⦄, x ⤳ y → f x = f y → x = y)
  (hU : IsOpen U) (hgen : ∀ n : ℕ, 0 < n → ∀ y ∈ U, (f^[n]) ⁻¹' {y} = {y} → y = genericPoint X)
include hc hs ho hi hU hgen

/-- Any component of the inverse orbit closure meeting `U` has to contain
    the generic point of the ambient space. -/
theorem dense_of_mem {x : X} (hx : x ∈ U) : Dense (inverseOrbit f x) := by
  have hV := preimage_closure_inverseOrbit hc hs ho x
  obtain ⟨η, hη, hηx⟩ := exists_componentPoint isClosed_closure
    (subset_closure (show x ∈ inverseOrbit f x from mem_inverseOrbit.mpr ⟨0, rfl⟩))
  obtain ⟨n, hn, hsingle⟩ := singleton_fibers_componentPoints hc hs hi isClosed_closure hV.le
  have e := hgen n hn η (hηx.mem_open hU hx) (hsingle η hη)
  have hηV := componentPoints_subset hη
  rw [e] at hηV
  exact fun y ↦ (genericPoint_specializes y).mem_closed isClosed_closure hηV

theorem disjoint_exceptional : Disjoint (exceptional f) U :=
  Set.disjoint_left.mpr fun _ hx hu ↦ hx (dense_of_mem hc hs ho hi hU hgen hu)

/-- It suffices that a single preimage under any member of a commuting
    family (in particular, a monoid action) lies in the good open. -/
theorem dense_of_preimage_meets {ι : Type*} (H : ι → X → X)
    (hcont : ∀ i, Continuous (H i)) (hsurj : ∀ i, Surjective (H i))
    (hcomm : ∀ i, Function.Commute (H i) f) {x : X}
    (hx : ((⋃ i, (H i) ⁻¹' {x}) ∩ U).Nonempty) : Dense (inverseOrbit f x) := by
  obtain ⟨y, hy, hyU⟩ := hx
  obtain ⟨i, hi'⟩ := Set.mem_iUnion.mp hy
  change H i y = x at hi'
  rw [← hi']
  exact dense_map (hcont i) (hsurj i) (hcomm i) (dense_of_mem hc hs ho hi hU hgen hyU)

variable (hd : Dense U)
include hd

/-- The nonexceptional locus is precisely the forward saturation of `U`. -/
theorem compl_exceptional_eq : (exceptional f)ᶜ = ⋃ n : ℕ, f^[n] '' U := by
  ext x
  change ¬¬ Dense (inverseOrbit f x) ↔ _
  rw [not_not, Set.mem_iUnion]
  constructor
  · intro hx
    obtain ⟨y, hy, hu⟩ := hx.exists_mem_open hU hd.nonempty
    obtain ⟨n, hn⟩ := mem_inverseOrbit.mp hy
    exact ⟨n, y, hu, hn⟩
  · rintro ⟨n, y, hy, rfl⟩
    exact dense_map (hc.iterate n) (hs.iterate n) ((Function.Commute.refl f).iterate_left n)
      (dense_of_mem hc hs ho hi hU hgen hy)

theorem isClosed_exceptional : IsClosed (exceptional f) := by
  rw [← isOpen_compl_iff, compl_exceptional_eq hc hs ho hi hU hgen hd]
  apply isOpen_iUnion
  intro n
  rw [Set.image_iterate_eq]
  induction n with
  | zero => exact hU
  | succ n ih => rw [iterate_succ_apply']; exact ho _ ih

theorem exceptional_ssubset : exceptional f ⊂ Set.univ := by
  obtain ⟨x, hx⟩ := hd.nonempty
  exact (Set.ssubset_iff_of_subset (Set.subset_univ _)).mpr
    ⟨x, trivial, fun he ↦ he (dense_of_mem hc hs ho hi hU hgen hx)⟩

end TorsionFields.Geometry.ExceptionalOrbit

#print axioms TorsionFields.Geometry.ExceptionalOrbit.permutes_components
#print axioms TorsionFields.Geometry.ExceptionalOrbit.singleton_fibers_componentPoints
#print axioms TorsionFields.Geometry.ExceptionalOrbit.disjoint_exceptional
#print axioms TorsionFields.Geometry.ExceptionalOrbit.isClosed_exceptional
#print axioms TorsionFields.Geometry.ExceptionalOrbit.exceptional_ssubset
#print axioms TorsionFields.Geometry.ExceptionalOrbit.preimage_exceptional
#print axioms TorsionFields.Geometry.ExceptionalOrbit.dense_of_preimage_meets
