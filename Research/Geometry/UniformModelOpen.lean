import Research.Geometry.UniformModelOpenBase

/-! Simultaneous étaleness of returns through a smooth open of the arithmetic model. -/
noncomputable section
namespace TorsionFields.Geometry.Model
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField TopologicalSpace

/-- Descend étaleness through a chart of the normalization. Both endpoints
must be on the chart; its full inverse image in the normalization is used
to identify the endpoint of the lifted map. -/
private lemma etale_on_projection_chart {Z X : Scheme.{0}} (π : Z ⟶ X) {V : X.Opens}
    [IsOpenImmersion ((π ⁻¹ᵁ V).ι ≫ π)] {W : Z.Opens} (hW : W ≤ π ⁻¹ᵁ V)
    (f : X ⟶ X) (F : Z ⟶ Z) (e : F ≫ π = π ≫ f) (het : Etale (F ∣_ W))
    {P : X} (hP : P ∈ Set.range (W.ι ≫ π)) (hQ : f P ∈ Set.range (W.ι ≫ π)) :
    ∃ D : X.Opens, P ∈ D ∧ Etale (D.ι ≫ f) := by
  obtain ⟨p, hp⟩ := hP
  obtain ⟨q, hq⟩ := hQ
  change π p.val = P at hp
  change π q.val = f P at hq
  have he : π (F p.val) = π q.val := by
    rw [← Scheme.Hom.comp_apply, e, Scheme.Hom.comp_apply, hp, hq]
  have hF : F p.val ∈ π ⁻¹ᵁ V := by
    rw [Scheme.Hom.mem_preimage, he]
    exact hW q.property
  have hq' : F p.val = q.val := by
    have hi := ((π ⁻¹ᵁ V).ι ≫ π).isOpenEmbedding.injective
    exact congrArg Subtype.val (hi (show ((π ⁻¹ᵁ V).ι ≫ π) ⟨_, hF⟩ =
      ((π ⁻¹ᵁ V).ι ≫ π) ⟨_, hW q.property⟩ from he))
  let T := W ⊓ F ⁻¹ᵁ W
  have hpT : p.val ∈ T := ⟨p.property, show F p.val ∈ W by rw [hq']; exact q.property⟩
  have hπ := openImmersion_on_smaller_open π hW
  let k := T.ι ≫ π
  have hk : IsOpenImmersion k := openImmersion_on_smaller_open π (show T ≤ W from inf_le_left)
  have hkf : Etale (k ≫ f) := by
    have eq : k ≫ f = Z.homOfLE (show T ≤ F ⁻¹ᵁ W from inf_le_right) ≫
        (F ∣_ W) ≫ W.ι ≫ π := by
      rw [morphismRestrict_ι_assoc, Scheme.homOfLE_ι_assoc, e]
      exact Category.assoc _ _ _
    rw [eq]
    infer_instance
  refine ⟨k.opensRange, ⟨⟨p.val, hpT⟩, hp⟩, ?_⟩
  rw [← k.isoOpensRange_inv_comp, Category.assoc]
  infer_instance

variable {K L : Type} [Field K] [NumberField K] [Field L] [Algebra K L] (Y : Model K)

/-- A periodic generic point cannot be carried to a proper specialization. -/
lemma geometricEnd_eq_of_power_fixed {x : Y.geometricFiber L} {a : Id K} {m : ℕ}
    (hm : 0 < m) (h : Y.geometricEnd L (a ^ m) x = x) (hs : x ⤳ Y.geometricEnd L a x) :
    Y.geometricEnd L a x = x := by
  have hchain (n : ℕ) : x ⤳ Y.geometricEnd L (a ^ n) x := by
    induction n with
    | zero => rw [pow_zero, geometricEnd, Y.baseEnd_one]; exact specializes_refl _
    | succ n ih =>
      rw [pow_succ, Y.geometricEnd_mul, Scheme.Hom.comp_apply]
      exact hs.trans (ih.map (Y.geometricEnd L a).continuous)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [pow_succ, Y.geometricEnd_mul, Scheme.Hom.comp_apply] at h
  have hr := (hchain n).map (Y.geometricEnd L a).continuous
  rw [h] at hr
  exact (hr.antisymm hs).eq

variable [IsProper Y.π]

/-- The non-normal generic fiber has a single open usable by every ideal.
If both endpoints are there, the operator necessarily returns the component. -/
theorem exists_uniform_generic_open [NumberField L] [IsReduced (Y.geometricFiber L)]
    {x : Y.geometricFiber L} (hx : x ∈ genericPoints (Y.geometricFiber L))
    {m : ℕ} (hm : 0 < m) (fix : ∀ a : Id K, Y.geometricEnd L (a ^ m) x = x) :
    ∃ U : (Y.geometricFiber L).Opens, x ∈ U ∧ (U : Set (Y.geometricFiber L)) ⊆ closure {x} ∧
      ∀ (a : Id K) (P : Y.geometricFiber L), P ∈ U → Y.geometricEnd L a P ∈ U →
        Y.geometricEnd L a x = x ∧
          ∃ D : (Y.geometricFiber L).Opens, P ∈ D ∧ Etale (D.ι ≫ Y.geometricEnd L a) := by
  obtain ⟨V, hxV, hV, hi⟩ := Y.normalProjection_openImmersion hx
  let π := Y.normalProjection x
  let η := _root_.genericPoint (Y.normalComponent x)
  have hη : π η = x := Y.normalProjection_generic x
  have : Nonempty (π ⁻¹ᵁ V) := ⟨η, show π η ∈ V from hη.symm ▸ hxV⟩
  obtain ⟨W, hW, hd, _, he⟩ := Y.uniform_etale_returns hm fix (π ⁻¹ᵁ V)
  have hw := openImmersion_on_smaller_open π hW
  let U := (W.ι ≫ π).opensRange
  have hxU : x ∈ U := by
    obtain ⟨p, hp⟩ := hd.nonempty
    exact ⟨⟨η, (genericPoint_specializes p).mem_open W.isOpen hp⟩, hη⟩
  have hUV : U ≤ V := by
    rintro _ ⟨p, rfl⟩
    exact hW p.property
  refine ⟨U, hxU, fun _ h ↦ hV (hUV h), ?_⟩
  intro a P hP hQ
  have hs : x ⤳ P := specializes_iff_mem_closure.mpr (hV (hUV hP))
  have ha : Y.geometricEnd L a x = x := Y.geometricEnd_eq_of_power_fixed hm (fix a)
    (specializes_iff_mem_closure.mpr (hV (hUV
      ((hs.map (Y.geometricEnd L a).continuous).mem_open U.isOpen hQ))))
  exact ⟨ha, etale_on_projection_chart π hW _ _ (Y.normalReturn_projection ha) (he a ha) hP hQ⟩

/-- The open is on the original arithmetic model. Only its generic fiber is
used for the simultaneous étaleness assertion. -/
theorem exists_uniform_model_open [IsReduced Y.X] {x : Y.geometricFiber K}
    (hx : x ∈ genericPoints (Y.geometricFiber K)) {m : ℕ} (hm : 0 < m)
    (fix : ∀ a : Id K, Y.geometricEnd K (a ^ m) x = x) :
    ∃ U : Y.X.Opens, pullback.fst Y.π (genericMap K K) x ∈ U ∧ Smooth (U.ι ≫ Y.π) ∧
      ∀ (a : Id K) (P : Y.geometricFiber K), pullback.fst Y.π (genericMap K K) P ∈ U →
        pullback.fst Y.π (genericMap K K) (Y.geometricEnd K a P) ∈ U →
        Y.geometricEnd K a x = x ∧
          ∃ V : (Y.geometricFiber K).Opens, P ∈ V ∧ Etale (V.ι ≫ Y.geometricEnd K a) := by
  have := Y.geometricFiber_self_reduced
  have := genericMap_isPreimmersion K
  obtain ⟨D, hxD, _, hd⟩ := Y.exists_uniform_generic_open hx hm fix
  let j := pullback.fst Y.π (genericMap K K)
  obtain ⟨B, hB, he⟩ := j.isEmbedding.isInducing.isOpen_iff.mp D.isOpen
  let U : Y.X.Opens := ⟨B, hB⟩ ⊓ Y.π.smoothLocus
  have hxB : j x ∈ B := by rw [← Set.mem_preimage, he]; exact hxD
  refine ⟨U, ⟨hxB, Y.genericPoint_mem_model_smoothLocus hx⟩, ?_, ?_⟩
  · rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
    exact top_unique fun p _ ↦ p.property.2
  · have hsub : j ⁻¹ᵁ U ≤ D := by
      intro p hp
      rw [← SetLike.mem_coe, ← he]
      exact hp.1
    exact fun a P hP hQ ↦ hd a P (hsub hP) (hsub hQ)

#print axioms exists_uniform_generic_open
#print axioms exists_uniform_model_open
end TorsionFields.Geometry.Model
