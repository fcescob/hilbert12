import Research.Geometry.StableClosure

/-! The minimal generic image as a reduced proper model.  An arbitrary
operator first gives a reduced image subsystem, with the identity giving
the reduction.  The same minimal ideal works after every change of base. -/
noncomputable section
namespace TorsionFields.Geometry.Model
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField TopologicalSpace
open StableImage

variable {K : Type} [Field K] [NumberField K] (Y : Model K)

/-- The reduced closure of the generic image of one ideal operator. -/
def imageSubsystem (a : Id K) : Y.ClosedSubsystem := by
  refine Y.stableClosure (Y.ψ a '' (Y.π ⁻¹' {(⊥ : PrimeSpectrum (𝓞 K))})) ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    change (Y.ψ a ≫ Y.π) x = _
    rw [Y.over]
    exact hx
  · rintro b _ ⟨x, hx, rfl⟩
    refine ⟨Y.ψ b x, ?_, ?_⟩
    · change (Y.ψ b ≫ Y.π) x = _
      rw [Y.over]
      exact hx
    · exact congrArg (fun f : Y.X ⟶ Y.X ↦ f x) (Y.commute b a)

instance imageSubsystem_reduced (a : Id K) : AlgebraicGeometry.IsReduced (Y.imageSubsystem a).model.X := by
  unfold imageSubsystem
  apply stableClosure_reduced

theorem imageSubsystem_range_closure (a : Id K) : Set.range (Y.imageSubsystem a).ι =
    closure (Y.ψ a '' (Y.π ⁻¹' {(⊥ : PrimeSpectrum (𝓞 K))})) := by
  unfold imageSubsystem
  apply range_stableClosure

/-- Reduction is harmless even without properness. -/
abbrev reduction : Y.ClosedSubsystem := Y.imageSubsystem 1

lemma reduction_range : Set.range Y.reduction.ι = Set.univ := by
  rw [reduction, Y.imageSubsystem_range_closure, Y.one]
  change closure (id '' (Y.π ⁻¹' {(⊥ : PrimeSpectrum (𝓞 K))})) = _
  rw [Set.image_id, Y.dense_genericLocus.closure_eq]

lemma reduction_range_baseMap {T : Scheme.{0}} (g : T ⟶ Base K) :
    Set.range (Y.reduction.baseMap g) = Set.univ := by
  rw [ClosedSubsystem.range_baseMap, Y.reduction_range, Set.preimage_univ]

lemma reduction_range_push (F : Type) [Field F] [Algebra K F] :
    Set.range (Y.reduction.push (F := F)) = Set.univ := by
  rw [ClosedSubsystem.range_push, Y.reduction_range_baseMap, Set.preimage_univ]

theorem reduction_dim : Y.reduction.model.dim = Y.dim := by
  rw [ClosedSubsystem.dim_eq _ K, Y.reduction_range_baseMap]
  exact IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ Y.genericFiber).isHomeomorph

theorem reduction_periodicField [Algebra K ℂ] : Y.reduction.model.periodicField = Y.periodicField := by
  rw [ClosedSubsystem.periodicField_eq, Y.reduction_range_push]
  simp only [Set.mem_univ, and_true, periodicField]

theorem reduction_finiteField [Algebra K ℂ] : Y.reduction.model.finiteField = Y.finiteField := by
  rw [ClosedSubsystem.finiteField_eq, Y.reduction_range_push]
  simp only [Set.mem_univ, and_true, finiteField]

variable [IsProper Y.π]

/-- Properness and density of the generic locus identify the integral
closure with the entire image, even over primes of bad reduction. -/
theorem imageSubsystem_range (a : Id K) : Set.range (Y.imageSubsystem a).ι = Set.range (Y.ψ a) := by
  have : IsProper (Y.ψ a ≫ Y.π) := by rw [Y.over]; infer_instance
  have : IsProper (Y.ψ a) := .of_comp _ Y.π
  rw [Y.imageSubsystem_range_closure,
    (Y.ψ a).isClosedMap.closure_image_eq_of_continuous (Y.ψ a).continuous,
    Y.dense_genericLocus.closure_eq, Set.image_univ]

theorem imageSubsystem_range_baseMap {T : Scheme.{0}} (g : T ⟶ Base K) (a : Id K) :
    Set.range ((Y.imageSubsystem a).baseMap g) = Set.range (Y.baseEnd g a) := by
  rw [ClosedSubsystem.range_baseMap, Y.imageSubsystem_range, Y.range_baseEnd]

theorem imageSubsystem_dim (a : Id K) : (Y.imageSubsystem a).model.dim = Y.dim := by
  have := Y.isFinite_geometricEnd K a
  rw [ClosedSubsystem.dim_eq _ K, Y.imageSubsystem_range_baseMap]
  exact (dim_range (Y.geometricEnd K a)).trans (Y.geometricFiber_dim K)

private lemma exists_toImageSubsystem (a : Id K) :
    ∃ f : Y.reduction.model.X ⟶ (Y.imageSubsystem a).model.X,
      f ≫ (Y.imageSubsystem a).ι = Y.reduction.ι ≫ Y.ψ a := by
  refine StableClosure.exists_lift _ _ ?_
  rw [Y.imageSubsystem_range]
  exact Set.range_comp_subset_range Y.reduction.ι (Y.ψ a)

/-- The actual map from the reduction to the reduced image.  Passing to the
reduction of the source is necessary for this scheme-theoretic statement. -/
def toImageSubsystem (a : Id K) : Y.reduction.model.X ⟶ (Y.imageSubsystem a).model.X :=
  (Y.exists_toImageSubsystem a).choose

@[reassoc] lemma toImageSubsystem_ι (a : Id K) :
    Y.toImageSubsystem a ≫ (Y.imageSubsystem a).ι = Y.reduction.ι ≫ Y.ψ a :=
  (Y.exists_toImageSubsystem a).choose_spec

lemma toImageSubsystem_over (a : Id K) :
    Y.toImageSubsystem a ≫ (Y.imageSubsystem a).model.π = Y.reduction.model.π := by
  rw [← ClosedSubsystem.over, Y.toImageSubsystem_ι_assoc, Y.over, ClosedSubsystem.over]

lemma toImageSubsystem_equivariant (a b : Id K) :
    Y.reduction.model.ψ b ≫ Y.toImageSubsystem a = Y.toImageSubsystem a ≫ (Y.imageSubsystem a).model.ψ b := by
  apply (cancel_mono (Y.imageSubsystem a).ι).mp
  rw [Category.assoc, Y.toImageSubsystem_ι, ← Category.assoc, ClosedSubsystem.equivariant,
    Category.assoc, Y.commute b a, Category.assoc, ClosedSubsystem.equivariant, Y.toImageSubsystem_ι_assoc]

/-- On every generic fiber the factor map to the reduced image is a finite
surjection.  In particular this applies to `a = Y.stableIdeal`. -/
theorem finite_surjection_toImageSubsystem (F : Type) [Field F] [Algebra K F] (a : Id K) :
    ∃ f : Y.reduction.model.geometricFiber F ⟶ (Y.imageSubsystem a).model.geometricFiber F,
      IsFinite f ∧ Surjective f ∧ f ≫ (Y.imageSubsystem a).baseMap (genericMap K F) =
        Y.reduction.baseMap (genericMap K F) ≫ Y.geometricEnd F a := by
  let g := genericMap K F
  let Z := Y.imageSubsystem a
  let f := pullback.lift (pullback.fst Y.reduction.model.π g ≫ Y.toImageSubsystem a)
    (pullback.snd Y.reduction.model.π g) (f := Z.model.π) (g := g)
    (by rw [Category.assoc, Y.toImageSubsystem_over, pullback.condition])
  have he : f ≫ Z.baseMap g = Y.reduction.baseMap g ≫ Y.geometricEnd F a := by
    apply pullback.hom_ext <;> simp [f, Z, geometricEnd, g, Y.toImageSubsystem_ι]
  refine ⟨f, ?_, ?_, he⟩
  · have := Y.isFinite_geometricEnd F a
    apply (IsFinite.comp_iff (g := Z.baseMap g)).mp
    rw [he]
    infer_instance
  · apply (surjective_iff _).mpr
    intro x
    obtain ⟨y, hy⟩ := (Y.imageSubsystem_range_baseMap g a).le (Set.mem_range_self x)
    obtain ⟨z, rfl⟩ := Set.range_eq_univ.mp (Y.reduction_range_baseMap g) y
    refine ⟨z, (Z.baseMap g).isEmbedding.injective ?_⟩
    change (f ≫ Z.baseMap g) z = _
    rw [he]
    exact hy

/-- The minimal reduced image, as an integral proper Frobenius system. -/
abbrev stableSubsystem : Y.ClosedSubsystem := Y.imageSubsystem Y.stableIdeal

theorem stableSubsystem_range : Set.range Y.stableSubsystem.ι = Set.range (Y.ψ Y.stableIdeal) :=
  Y.imageSubsystem_range _

theorem stableSubsystem_dim : Y.stableSubsystem.model.dim = Y.dim := Y.imageSubsystem_dim _

theorem stableSubsystem_ψ_surjective (a : Id K) : Function.Surjective (Y.stableSubsystem.model.ψ a) := by
  intro x
  have h : Set.range (Y.stableSubsystem.ι ≫ Y.ψ a) = Set.range Y.stableSubsystem.ι := by
    change Set.range (Y.ψ a ∘ Y.stableSubsystem.ι) = _
    rw [Set.range_comp, Y.stableSubsystem_range, ← Set.range_comp]
    change Set.range (Y.ψ Y.stableIdeal ≫ Y.ψ a) = _
    rw [← Y.mul, Y.stableIdeal_mul]
  rw [← ClosedSubsystem.equivariant] at h
  obtain ⟨y, hy⟩ := h.ge (Set.mem_range_self x)
  exact ⟨y, Y.stableSubsystem.ι.isEmbedding.injective hy⟩

theorem stableSubsystem_baseEnd_surjective {T : Scheme.{0}} (g : T ⟶ Base K) (a : Id K) :
    Function.Surjective (Y.stableSubsystem.model.baseEnd g a) := by
  rw [ClosedSubsystem.baseEnd_surjective_iff, stableSubsystem, Y.imageSubsystem_range_baseMap]
  exact Y.baseEnd_stable_range g a

section Fiber
variable (F : Type) [Field F] [Algebra K F]

theorem stableSubsystem_range_baseMap :
    Set.range (Y.stableSubsystem.baseMap (genericMap K F)) = Y.stableImage F :=
  Y.imageSubsystem_range_baseMap _ _

theorem stableSubsystem_range_minimal :
    Set.range (Y.stableSubsystem.baseMap (genericMap K F)) = ⋂ a, Set.range (Y.geometricEnd F a) :=
  (Y.stableSubsystem_range_baseMap F).trans (Y.stableImage_eq_iInter F)

/-- In particular, over the algebraic closure no new components occur. -/
theorem stableSubsystem_components :
    componentsIn (Set.range (Y.stableSubsystem.baseMap (genericMap K F))) ⊆
      irreducibleComponents (Y.geometricFiber F) := by
  rw [Y.stableSubsystem_range_baseMap]
  exact Y.stableImage_components_subset F

theorem stableSubsystem_range_push :
    Set.range (Y.stableSubsystem.push (F := F)) = {P : Y.Pt F | Y.geometricPoint P ∈ Y.stableImage F} := by
  rw [ClosedSubsystem.range_push, Y.stableSubsystem_range_baseMap]
  rfl

/-- Over algebraically closed fields the range is also the actual image
on field-valued points, not just a condition on underlying scheme points. -/
theorem stableSubsystem_range_act [IsAlgClosed F] :
    Set.range (Y.stableSubsystem.push (F := F)) = Set.range (Y.act (F := F) Y.stableIdeal) := by
  rw [Y.stableSubsystem_range_push]
  refine Set.Subset.antisymm ((Y.stableImage_act (F := F) Y.stableIdeal).ge.trans
    (Set.image_subset_range _ _)) ?_
  rintro _ ⟨P, rfl⟩
  change Y.geometricPoint (Y.act _ P) ∈ Y.stableImage F
  rw [Y.geometricPoint_act]
  exact Set.mem_range_self _

theorem stableSubsystem_act_surjective [IsAlgClosed F] (a : Id K) :
    Function.Surjective (Y.stableSubsystem.model.act (F := F) a) := by
  intro P
  have h := Y.stableImage_act (F := F) a
  rw [← Y.stableSubsystem_range_push F] at h
  obtain ⟨_, ⟨Q, rfl⟩, hQ⟩ := h.ge (Set.mem_range_self P)
  exact ⟨Q, Y.stableSubsystem.push_injective ((Y.stableSubsystem.push_act a Q).trans hQ)⟩

end Fiber

variable [Algebra K ℂ]

theorem stableSubsystem_finiteField : Y.stableSubsystem.model.finiteField =
    Y.fieldOf (fun P ↦ Y.FiniteOrbit P ∧ Y.geometricPoint P ∈ Y.stableImage ℂ) := by
  rw [ClosedSubsystem.finiteField_eq, Y.stableSubsystem_range_push]
  rfl

theorem stableSubsystem_periodicField : Y.stableSubsystem.model.periodicField =
    Y.fieldOf (fun P ↦ Y.FiniteOrbit P ∧ Y.geometricPoint P ∈ Y.stableImage ℂ) := by
  rw [periodicField_eq_finiteField, Y.stableSubsystem_finiteField]

#print axioms reduction_periodicField
#print axioms imageSubsystem_range
#print axioms finite_surjection_toImageSubsystem
#print axioms stableSubsystem_dim
#print axioms stableSubsystem_ψ_surjective
#print axioms stableSubsystem_baseEnd_surjective
#print axioms stableSubsystem_range_minimal
#print axioms stableSubsystem_components
#print axioms stableSubsystem_range_act
#print axioms stableSubsystem_act_surjective
#print axioms stableSubsystem_periodicField
end TorsionFields.Geometry.Model
