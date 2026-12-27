import Research.Geometry.TangentMatrix
import Research.Geometry.UniformModelOpenBase
import Lib.General.Geometry.GeometricPoints
import Lib.Shimura.WeakNeron.ProperTorsion.ClosedDimension

/-! Relative dimension on a smooth open of the model, with the same rank for
tangent vectors valued in any extension field of the number field. -/
noncomputable section
namespace TorsionFields.Geometry.Model
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField TopologicalSpace Topology

variable {K : Type} [Field K] [NumberField K] (Y : Model K)

/-- Shrink inside the specified smooth open. The affine chart on the open
subscheme gives a chart on the model by the restriction isomorphism. -/
theorem exists_tangent_open_of_smooth (U : Y.X.Opens) [Smooth (U.ι ≫ Y.π)]
    {y : Y.X} (hy : y ∈ U) :
    ∃ (V : Y.X.Opens) (d : ℕ), y ∈ V ∧ V ≤ U ∧ SmoothOfRelativeDimension d (V.ι ≫ Y.π) ∧
      ∀ {D : Type} [Field D] [Algebra K D] (P : Y.Pt D), Y.tangentPoint P ∈ V →
        Module.finrank D (Y.TangentSpace P) = d := by
  obtain ⟨W, hW, T, hT, ht, e, hs⟩ := Smooth.exists_isStandardSmooth (U.ι ≫ Y.π) ⟨y, hy⟩
  obtain ⟨d, hd⟩ := New.exists_isStandardSmoothOfRelativeDimension hs
  let V := U.ι ''ᵁ T
  have hV : IsAffineOpen V := hT.image_of_isOpenImmersion U.ι
  have e' : V ≤ Y.π ⁻¹ᵁ W := Set.image_subset_iff.mpr e
  have hd' : RingHom.IsStandardSmoothOfRelativeDimension d (Y.π.appLE W V e').hom := by
    rw [← Scheme.Hom.appLE_comp_appLE U.ι Y.π W (U.ι ''ᵁ T) T e' (U.ι.preimage_image_eq T).ge,
      ← U.ι.appIso_hom', CommRingCat.hom_comp,
      RingHom.isStandardSmoothOfRelativeDimension_respectsIso.cancel_right_isIso] at hd
    exact hd
  refine ⟨V, d, ⟨⟨y, hy⟩, ht, rfl⟩, U.ι_image_le T, ?_, fun P hP ↦
    Y.finrank_tangentSpace_of_chart P hW hV hP e' hd'⟩
  have := New.smoothOfRelativeDimension_fromSpec_comp hW hV e' hd'
  rw [← hV.isoSpec_hom_fromSpec_assoc]
  simpa only [zero_add] using smoothOfRelativeDimension_comp 0 d hV.isoSpec.hom (hV.fromSpec ≫ Y.π)

/-- A nonempty smooth open of relative dimension `d` contributes a nonempty
open of that dimension to the generic fiber. The other components can have
different dimensions. -/
theorem relativeDimension_le_dim (U : Y.X.Opens) (d : ℕ)
    (hs : SmoothOfRelativeDimension d (U.ι ≫ Y.π)) (hne : (U : Set Y.X).Nonempty) :
    (d : WithBot ℕ∞) ≤ Y.dim := by
  let g := genericMap K K
  let Z := pullback (U.ι ≫ Y.π) g
  let f := pullback.snd (U.ι ≫ Y.π) g
  let j : Z ⟶ Y.genericFiber := (pullbackRightPullbackFstIso Y.π g U.ι).inv ≫
    pullback.snd U.ι (pullback.fst Y.π g)
  have hf : SmoothOfRelativeDimension d f := (smoothOfRelativeDimension_isStableUnderBaseChange d
    ).of_isPullback (IsPullback.of_hasPullback (U.ι ≫ Y.π) g) hs
  obtain ⟨x, hx, hxU⟩ := Y.dense_genericLocus.exists_mem_open U.isOpen hne
  have he : (U.ι ≫ Y.π) ⟨x, hxU⟩ = g (IsLocalRing.closedPoint K) :=
    (show Y.π x = (⊥ : PrimeSpectrum (𝓞 K)) from hx).trans (genericMap_apply _).symm
  obtain ⟨z, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := U.ι ≫ Y.π) (g := g)
    ⟨x, hxU⟩ (IsLocalRing.closedPoint K) he
  obtain ⟨A, hA, hz, -⟩ := exists_isAffineOpen_mem_and_subset (show z ∈ (⊤ : Z.Opens) from trivial)
  have hdim : topologicalKrullDim (A : Scheme) = d :=
    (IsHomeomorph.topologicalKrullDim_eq _ hA.isoSpec.hom.homeomorph.isHomeomorph).trans
      ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim Γ(Z, A)).trans
        (New.WeakNeron.ProperTorsion.ringKrullDim_affineOpen K Z f d hf A hA ⟨z, hz⟩))
  exact hdim.ge.trans (A.ι ≫ j).isOpenEmbedding.isInducing.topologicalKrullDim_le

/-- The tangent rank at a smooth point is bounded by the generic fiber dimension,
without any restriction on the field of definition of the point. -/
theorem finrank_tangentSpace_le_dim (U : Y.X.Opens) [Smooth (U.ι ≫ Y.π)]
    {D : Type} [Field D] [Algebra K D] (P : Y.Pt D) (hP : Y.tangentPoint P ∈ U) :
    (Module.finrank D (Y.TangentSpace P) : WithBot ℕ∞) ≤ Y.dim := by
  obtain ⟨V, d, hV, -, hs, hd⟩ := Y.exists_tangent_open_of_smooth U hP
  rw [hd P hV]
  exact Y.relativeDimension_le_dim V d hs ⟨_, hV⟩

variable [IsReduced Y.X]

/-- The open may be shrunk inside any previously chosen neighborhood, for
example one carrying a uniform étaleness assertion. This includes rank zero. -/
theorem exists_tangent_open_at_le {x : Y.genericFiber} (hx : x ∈ genericPoints Y.genericFiber)
    (U : Y.X.Opens) (hU : pullback.fst Y.π (genericMap K K) x ∈ U) :
    ∃ (V : Y.X.Opens) (d : ℕ), pullback.fst Y.π (genericMap K K) x ∈ V ∧ V ≤ U ∧
      SmoothOfRelativeDimension d (V.ι ≫ Y.π) ∧
      ∀ {D : Type} [Field D] [Algebra K D] (P : Y.Pt D), Y.tangentPoint P ∈ V →
        Module.finrank D (Y.TangentSpace P) = d := by
  let W := U ⊓ Y.π.smoothLocus
  have hs : Smooth (W.ι ≫ Y.π) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq, ← top_le_iff]
    exact fun z _ ↦ z.property.2
  obtain ⟨V, d, hV, hVW, hd⟩ := Y.exists_tangent_open_of_smooth W
    (show pullback.fst Y.π (genericMap K K) x ∈ W from ⟨hU, Y.genericPoint_mem_model_smoothLocus hx⟩)
  exact ⟨V, d, hV, hVW.trans inf_le_left, hd⟩

theorem exists_tangent_open_at {x : Y.genericFiber} (hx : x ∈ genericPoints Y.genericFiber) :
    ∃ (U : Y.X.Opens) (d : ℕ), pullback.fst Y.π (genericMap K K) x ∈ U ∧
      SmoothOfRelativeDimension d (U.ι ≫ Y.π) ∧
      ∀ {D : Type} [Field D] [Algebra K D] (P : Y.Pt D), Y.tangentPoint P ∈ U →
        Module.finrank D (Y.TangentSpace P) = d := by
  obtain ⟨U, d, hy, -, h⟩ := Y.exists_tangent_open_at_le hx ⊤ trivial
  exact ⟨U, d, hy, h⟩

#print axioms exists_tangent_open_of_smooth
#print axioms relativeDimension_le_dim
#print axioms finrank_tangentSpace_le_dim
#print axioms exists_tangent_open_at_le
#print axioms exists_tangent_open_at
end TorsionFields.Geometry.Model
