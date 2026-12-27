import Research.Geometry.StableImageDimension

noncomputable section
namespace TorsionFields.Geometry.StableImage
open AlgebraicGeometry CategoryTheory TopologicalSpace Topology

variable {X : Scheme.{0}} {S C : Set X}

/-- The irreducible components of the subspace `S`, viewed in the ambient scheme. -/
def componentsIn (S : Set X) : Set (Set X) :=
  Set.image (Subtype.val : S → X) '' irreducibleComponents S

lemma component_subset (hC : C ∈ componentsIn S) : C ⊆ S := by
  obtain ⟨_, _, rfl⟩ := hC
  rintro _ ⟨x, _, rfl⟩
  exact x.property

lemma component_irreducible (hC : C ∈ componentsIn S) : IsIrreducible C := by
  obtain ⟨_, h, rfl⟩ := hC
  exact h.1.image _ continuous_subtype_val.continuousOn

lemma component_closed (hS : IsClosed S) (hC : C ∈ componentsIn S) : IsClosed C := by
  obtain ⟨_, h, rfl⟩ := hC
  exact hS.isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_of_mem_irreducibleComponents _ h)

lemma component_maximal (hC : C ∈ componentsIn S) {D : Set X} (hD : IsIrreducible D)
    (hDS : D ⊆ S) (hCD : C ⊆ D) : D ⊆ C := by
  obtain ⟨U, hU, rfl⟩ := hC
  have : IrreducibleSpace D := isIrreducible_iff_irreducibleSpace.mp hD
  have h := (IrreducibleSpace.isIrreducible_univ D).image (Set.inclusion hDS)
    (continuous_inclusion hDS).continuousOn
  rw [Set.image_univ, Set.range_inclusion] at h
  have hsub := hU.2 h (Set.image_subset_iff.mp hCD)
  exact fun x hx ↦ ⟨⟨x, hDS hx⟩, hsub hx, rfl⟩

lemma exists_component {x : X} (hx : x ∈ S) : ∃ C ∈ componentsIn S, x ∈ C := by
  let y : S := ⟨x, hx⟩
  exact ⟨_, ⟨_, irreducibleComponent_mem_irreducibleComponents y, rfl⟩,
    y, mem_irreducibleComponent, rfl⟩

lemma sUnion_componentsIn (S : Set X) : ⋃₀ componentsIn S = S :=
  Set.Subset.antisymm (Set.sUnion_subset fun _ h ↦ component_subset h)
    (fun _ hx ↦ Set.mem_sUnion.mpr (exists_component hx))

variable [NoetherianSpace X]

lemma finite_componentsIn (S : Set X) : (componentsIn S).Finite :=
  NoetherianSpace.finite_irreducibleComponents.image _

/-- There really is a component of maximum dimension, even when the scheme
is not equidimensional. -/
theorem exists_top_component (hS : IsClosed S) (hne : S.Nonempty) :
    ∃ C ∈ componentsIn S, topologicalKrullDim C = topologicalKrullDim S := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨C, hC, _⟩ := exists_component hx
  obtain ⟨D, hD⟩ := (finite_componentsIn S).exists_maximalFor
    (fun T : Set X ↦ topologicalKrullDim T) _ ⟨C, hC⟩
  refine ⟨D, hD.1, le_antisymm
    (IsEmbedding.inclusion (component_subset hD.1)).isInducing.topologicalKrullDim_le ?_⟩
  rw [closed_dim hS]
  refine iSup_le fun y ↦ ?_
  obtain ⟨T, hT, hy⟩ := exists_component y.property
  have hle : topologicalKrullDim T ≤ topologicalKrullDim D :=
    le_of_not_gt fun h ↦ h.not_ge (hD.le_of_le hT h.le)
  apply le_trans _ hle
  rw [closed_dim (component_closed hS hT)]
  exact le_iSup_of_le (⟨y.val, hy⟩ : T) le_rfl

/-- Surjectivity on a closed subspace gives a permutation of all its components:
a preimage of a generic point lies on a component mapping onto the desired
component. Finiteness of the set of components then gives bijectivity. -/
theorem permutes_components (f : X ⟶ X) [UniversallyClosed f] (hS : IsClosed S)
    (hf : f '' S = S) : Set.BijOn (Set.image f) (componentsIn S) (componentsIn S) := by
  have surj : Set.SurjOn (Set.image f) (componentsIn S) (componentsIn S) := by
    intro C hC
    have hη := (component_irreducible hC).isGenericPoint_genericPoint (component_closed hS hC)
    obtain ⟨x, hx, he⟩ := hf.ge (component_subset hC hη.mem)
    obtain ⟨D, hD, hdx⟩ := exists_component hx
    have hCD : C ⊆ f '' D := by
      rw [← hη.def]
      exact closure_minimal (Set.singleton_subset_iff.mpr ⟨x, hdx, he⟩)
        (f.isClosedMap _ (component_closed hS hD))
    exact ⟨D, hD, Set.Subset.antisymm
      (component_maximal hC ((component_irreducible hD).image _ f.continuous.continuousOn)
        ((Set.image_mono (component_subset hD)).trans hf.le) hCD) hCD⟩
  have hfin := finite_componentsIn S
  have hm := hfin.eq_of_subset_of_encard_le surj (Set.encard_image_le _ _)
  exact (hfin.surjOn_iff_bijOn_of_mapsTo (Set.mapsTo_iff_image_subset.mpr hm.ge)).mp surj

/-- Every component of a stabilized finite image was an original component.
If a larger irreducible set contained it, both generic points would be in the
same discrete fiber and comparable. -/
theorem components_range_subset (f : X ⟶ X) [IsFinite f] (hf : f '' Set.range f = Set.range f) :
    componentsIn (Set.range f) ⊆ irreducibleComponents X := by
  intro C hC
  have hs := f.isClosedMap.isClosed_range
  have him := (permutes_components f hs hf).mapsTo hC
  refine ⟨component_irreducible hC, ?_⟩
  intro D hD hCD
  have hsub : f '' closure D ⊆ f '' C := component_maximal him
    (hD.closure.image _ f.continuous.continuousOn) (Set.image_subset_range _ _)
    (Set.image_mono (hCD.trans subset_closure))
  have hη := hD.isGenericPoint_genericPoint_closure
  obtain ⟨y, hy, he⟩ := hsub ⟨_, hη.mem, rfl⟩
  have heq := (f.isDiscrete_preimage_singleton (f hD.genericPoint)).eq_of_specializes
    (hη.specializes (subset_closure (hCD hy))) rfl he
  exact subset_closure.trans (hη.def ▸ closure_minimal
    (Set.singleton_subset_iff.mpr (heq.symm ▸ hy)) (component_closed hs hC))

/-- Each dimension stratum of the component permutation is preserved. -/
theorem permutes_components_dim (f : X ⟶ X) [IsFinite f] (hS : IsClosed S)
    (hf : f '' S = S) (d : WithBot ℕ∞) :
    Set.BijOn (Set.image f) {C ∈ componentsIn S | topologicalKrullDim C = d}
      {C ∈ componentsIn S | topologicalKrullDim C = d} := by
  have h := permutes_components f hS hf
  have hd {T} (hT : T ∈ componentsIn S) := dim_image f (component_closed hS hT)
  refine ⟨fun T hT ↦ ⟨h.mapsTo hT.1, (hd hT.1).trans hT.2⟩,
    h.injOn.mono (fun _ hT ↦ hT.1), ?_⟩
  rintro T ⟨hT, he⟩
  obtain ⟨U, hU, rfl⟩ := h.surjOn hT
  exact ⟨U, ⟨hU, (hd hU).symm.trans he⟩, rfl⟩

#print axioms exists_top_component
#print axioms components_range_subset
#print axioms permutes_components_dim
end TorsionFields.Geometry.StableImage
