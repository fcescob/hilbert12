import Research.Geometry.ComponentPowers
import Research.Geometry.SliceReduced
import Research.Geometry.UniformModelOpenBase

/-! Smooth arithmetic neighborhoods on a single component and their special fibers. -/
noncomputable section
namespace TorsionFields.Geometry.Model
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField TopologicalSpace Filter

variable {K : Type} [Field K] [NumberField K] (Y : Model K)

/-- The arithmetic smooth locus is dense: the generic fiber is dense by flatness,
and on that fiber smoothness is detected over the perfect field `K`. -/
theorem dense_model_smoothLocus [IsReduced Y.X] : Dense (Y.π.smoothLocus : Set Y.X) := by
  have := genericPullback_fst_dominant Y.π
  have := Y.geometricFiber_self_reduced
  let j := pullback.fst Y.π (genericMap K K)
  let t := pullback.snd Y.π (genericMap K K)
  refine (j.denseRange.dense_image j.continuous t.dense_smoothLocus_of_perfectField).mono ?_
  rintro _ ⟨x, hx, rfl⟩
  exact (Y.genericProjection_mem_smoothLocus x).mpr hx

/-- An arithmetic open in the smooth locus belonging to just one component.
It meets every special fiber except at finitely many places, without properness. -/
theorem exists_smooth_component_open [IsReduced Y.X] {C : Set Y.X}
    (hC : C ∈ irreducibleComponents Y.X) :
    ∃ U : Y.X.Opens, hC.1.genericPoint ∈ U ∧ (U : Set Y.X) ⊆ C ∧
      (∀ D ∈ irreducibleComponents Y.X, D ≠ C → Disjoint (U : Set Y.X) D) ∧
      Smooth (U.ι ≫ Y.π) ∧
      ∀ᶠ v : Place K in cofinite, ∃ y ∈ U, Y.π y = ⟨v.asIdeal, inferInstance⟩ := by
  have := LocallyOfFiniteType.isLocallyNoetherian Y.π
  have := QuasiCompact.compactSpace_of_compactSpace Y.π
  have : AlgebraicGeometry.IsNoetherian Y.X := {}
  have : NoetherianSpace Y.X := AlgebraicGeometry.IsNoetherian.noetherianSpace
  obtain ⟨A, hA, hne, hAC⟩ := NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent C hC
  obtain ⟨x, hx, hxA⟩ := Y.dense_model_smoothLocus.exists_mem_open hA hne
  let U := (⟨A, hA⟩ : Y.X.Opens) ⊓ Y.π.smoothLocus
  have hxU : x ∈ U := ⟨hxA, hx⟩
  have hsub : (U : Set Y.X) ⊆ C := fun _ h ↦ hAC h.1
  have hc := isClosed_of_mem_irreducibleComponents C hC
  have hη := hC.1.isGenericPoint_genericPoint hc
  refine ⟨U, (hη.specializes (hAC hxA)).mem_open U.isOpen hxU, hsub, ?_, ?_,
    Y.eventually_meets_open U.isOpen ⟨x, hxU⟩⟩
  · intro D hD hne
    refine Set.disjoint_left.mpr fun z hz hzD ↦ ?_
    have hδ := hD.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents D hD)
    have hDC : D ⊆ C := by
      rw [← hδ.def]
      exact closure_minimal (Set.singleton_subset_iff.mpr
        (hsub ((hδ.specializes hzD).mem_open U.isOpen hz))) hc
    exact hne (Set.Subset.antisymm hDC (hD.2 hC.1 hDC))
  · rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
    exact top_unique fun z _ ↦ z.property.2

/-- The same open after any base change, with a point over the specified point
of the new base. No equality of residue fields is required. -/
theorem smooth_open_special_pullback {U : Y.X.Opens} (hs : Smooth (U.ι ≫ Y.π))
    {v : Place K} (hy : ∃ y ∈ U, Y.π y = ⟨v.asIdeal, inferInstance⟩)
    {T : Scheme.{0}} (h : T ⟶ Base K) {t : T} (ht : h t = ⟨v.asIdeal, inferInstance⟩) :
    let V := pullback.fst Y.π h ⁻¹ᵁ U
    Smooth (V.ι ≫ pullback.snd Y.π h) ∧ ∃ z ∈ V, pullback.snd Y.π h z = t := by
  obtain ⟨y, hyU, he⟩ := hy
  obtain ⟨z, hz, hz'⟩ := Scheme.Pullback.exists_preimage_pullback (f := Y.π) (g := h) y t
    (he.trans ht.symm)
  refine ⟨MorphismProperty.of_isPullback (P := @Smooth)
    ((isPullback_morphismRestrict (pullback.fst Y.π h) U).paste_vert (.of_hasPullback Y.π h)) hs,
    z, ?_, hz'⟩
  change pullback.fst Y.π h z ∈ U
  rwa [hz]

/-- The exceptional set is independent of the rational prime and the choice
of the map from the `p`-adic integers above the place. -/
theorem eventually_smooth_open_padic {U : Y.X.Opens} (hs : Smooth (U.ι ≫ Y.π))
    (hne : (U : Set Y.X).Nonempty) :
    ∀ᶠ v : Place K in cofinite, ∀ {p : ℕ} [Fact p.Prime] (h : Spec (.of ℤ_[p]) ⟶ Base K),
      h (IsLocalRing.closedPoint ℤ_[p]) = ⟨v.asIdeal, inferInstance⟩ →
        let V := pullback.fst Y.π h ⁻¹ᵁ U
        Smooth (V.ι ≫ pullback.snd Y.π h) ∧
          ∃ z ∈ V, pullback.snd Y.π h z = IsLocalRing.closedPoint ℤ_[p] := by
  filter_upwards [Y.eventually_meets_open U.isOpen hne] with v hv p _ h ht
  exact Y.smooth_open_special_pullback hs hv h (t := IsLocalRing.closedPoint ℤ_[p]) ht

#print axioms exists_smooth_component_open
#print axioms smooth_open_special_pullback
#print axioms eventually_smooth_open_padic
end TorsionFields.Geometry.Model
