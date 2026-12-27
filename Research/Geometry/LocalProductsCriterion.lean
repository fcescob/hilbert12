import Research.Geometry.LocalProductsDensity

noncomputable section
namespace TorsionFields.Geometry
open IntermediateField Filter RayClass GlobalClassFieldTheory.Reciprocity
open scoped Classical Topology Pointwise IsMulCommutative

variable {K : Type} [Field K] [NumberField K] {S : Set (Row K)}

section ContinuousImage
variable {G : Type*} [CommGroup G] [TopologicalSpace G] {f : IdeleGroup K →* G}

/-- The positive archimedean subgroup is connected, and its quotient is finite
by the real signs. In particular no restriction at infinity is necessary. -/
theorem finite_archimedean_image [TotallyDisconnectedSpace G] (hf : Continuous f) :
    (Set.range fun x : InfiniteIdeleGroup K => f (x, 1)).Finite := by
  let g := f.comp (MonoidHom.inl (InfiniteIdeleGroup K) (FiniteIdeleGroup K))
  have hg : Continuous g := hf.comp (continuous_id.prodMk continuous_const)
  have hc := (isConnected_narrowInfiniteCongruenceSubgroup (K := K)).isPreconnected.image
    g hg.continuousOn
  have h : g.ker.FiniteIndex := by
    apply Subgroup.finiteIndex_of_le (H := narrowInfiniteCongruenceSubgroup (K := K))
    intro x hx
    rw [MonoidHom.mem_ker, ← map_one g]
    exact hc.subsingleton (Set.mem_image_of_mem g hx)
      (Set.mem_image_of_mem g (Subgroup.one_mem _))
  rw [Subgroup.finiteIndex_iff, Subgroup.index_ker, Nat.card_ne_zero] at h
  exact h.2

variable [T2Space G]

/-- Finiteness isolates the identity in the image. One finite congruence
neighbourhood then kills every block away from the support of its modulus. -/
theorem eventually_map_blockKernel_eq_bot (hf : Continuous f)
    (h : Finite ((localKernel S).map f)) :
    ∀ᶠ v in cofinite, (blockKernel S v).map f = ⊥ := by
  let E := ((localKernel S).map f : Set G) \ {1}
  have hE : E.Finite := Set.Finite.sdiff (show ((localKernel S).map f : Set G).Finite from h)
  have hg : Continuous (fun x : FiniteIdeleGroup K => f (1, x)) :=
    hf.comp (continuous_const.prodMk continuous_id)
  obtain ⟨m, hm⟩ := exists_finiteCongruenceSubgroup_subset
    (hE.isClosed.isOpen_compl.preimage hg) (by
      change f 1 ∉ E
      rw [map_one]
      exact fun he => he.2 rfl)
  apply eventually_cofinite.mpr
  apply (m.support.finite_toSet.image (finitePlaceBelow (K := ℚ))).subset
  intro v hv
  by_contra hv'
  apply hv
  rw [Subgroup.map_eq_bot_iff]
  intro u hu
  rw [MonoidHom.mem_ker]
  by_contra hne
  have hc : u.2 ∈ finiteCongruenceSubgroup m := by
    apply mem_finiteCongruence_of_eq_one_on_support hu.1.1
    exact fun w hw => finite_eq_one_off_block hu w fun he => hv' ⟨w, hw, he⟩
  have hnot : f (1, u.2) ∉ E := hm hc
  rw [← hu.2.1, Prod.mk.eta] at hnot
  exact hnot ⟨⟨u, hu.1, rfl⟩, hne⟩

/-- When all blocks outside a finite list act trivially, the action is exactly
the product over that list and the archimedean factor. -/
theorem map_localKernel_eq_prod (hf : Continuous f) (s : Finset (Place ℚ))
    (hs : ∀ v ∉ s, (blockKernel S v).map f = ⊥) {u : IdeleGroup K} (hu : u ∈ localKernel S) :
    f u = f (u.1, 1) * ∏ v ∈ s, f (singleBlock K v u) := by
  apply tendsto_nhds_unique ((hf.tendsto u).comp (tendsto_prod_singleBlock hu))
  apply tendsto_nhds_of_eventually_eq
  refine eventually_atTop.mpr ⟨s, fun t ht => ?_⟩
  rw [Function.comp_apply, map_mul, map_prod]
  refine congrArg (f (u.1, 1) * ·) (Finset.prod_subset ht ?_).symm
  intro v _ hv
  exact MonoidHom.mem_ker.mp (((blockKernel S v).map_eq_bot_iff.mp (hs v hv))
    (singleBlock_mem_blockKernel hu v))

/-- Compactness turns an open kernel in a single block into a finite image;
conversely the closed kernel of a finite image is open. -/
theorem finite_map_blockKernel_iff_isOpen (hf : Continuous f) (S : Set (Row K)) (v : Place ℚ) :
    Finite ((blockKernel S v).map f) ↔ IsOpen {x : blockKernel S v | f x.val = 1} := by
  let g := f.comp (blockKernel S v).subtype
  have he : g.range = (blockKernel S v).map f := by rw [MonoidHom.range_comp, Subgroup.range_subtype]
  rw [← he]
  change Finite g.range ↔ IsOpen (g.ker : Set (blockKernel S v))
  constructor
  · intro h
    have : g.ker.FiniteIndex := by
      rw [Subgroup.finiteIndex_iff, Subgroup.index_ker, Nat.card_ne_zero]
      exact ⟨inferInstance, h⟩
    apply g.ker.isOpen_of_isClosed_of_finiteIndex
    exact isClosed_eq (hf.comp continuous_subtype_val) continuous_const
  · intro h
    have hd := g.ker.quotient_finite_of_isOpen h
    have hi : g.ker.index ≠ 0 := Subgroup.index_ne_zero_of_finite
    rw [Subgroup.index_ker, Nat.card_ne_zero] at hi
    exact hi.2

variable [TotallyDisconnectedSpace G]

/-- Only the exceptional blocks need finite-image proofs. -/
theorem finite_map_localKernel_of_blocks (hf : Continuous f) (s : Finset (Place ℚ))
    (hfin : ∀ v ∈ s, Finite ((blockKernel S v).map f))
    (hoff : ∀ v ∉ s, (blockKernel S v).map f = ⊥) : Finite ((localKernel S).map f) := by
  let V : s → Set G := fun v => (blockKernel S v.val).map f
  have hV : {x : s → G | ∀ v, x v ∈ V v}.Finite := Set.Finite.pi' fun v => hfin v.val v.property
  change ((localKernel S).map f : Set G).Finite
  apply ((finite_archimedean_image hf).mul (hV.image fun x => ∏ v, x v)).subset
  rintro _ ⟨u, hu, rfl⟩
  refine Set.mem_mul.mpr ⟨_, ⟨u.1, rfl⟩, _, ?_, (map_localKernel_eq_prod hf s hoff hu).symm⟩
  exact ⟨fun v => f (singleBlock K v.val u), fun v => ⟨_, singleBlock_mem_blockKernel hu v.val, rfl⟩,
    Finset.prod_attach s (fun v => f (singleBlock K v u))⟩

theorem finite_map_localKernel_iff_blocks (hf : Continuous f) (S : Set (Row K)) :
    Finite ((localKernel S).map f) ↔ (∀ v, Finite ((blockKernel S v).map f)) ∧
      ∀ᶠ v in cofinite, (blockKernel S v).map f = ⊥ := by
  constructor
  · intro h
    have h' : ((localKernel S).map f : Set G).Finite := h
    exact ⟨fun v => h'.subset (Subgroup.map_mono (blockKernel_le_localKernel S v)),
      eventually_map_blockKernel_eq_bot hf h⟩
  · rintro ⟨h, he⟩
    have hs := eventually_cofinite.mp he
    exact finite_map_localKernel_of_blocks hf hs.toFinset (fun v _ => h v)
      fun v hv => by_contra fun hn => hv (hs.mem_toFinset.mpr hn)

end ContinuousImage

variable [Algebra K ℂ] {L : IntermediateField K ℂ}

lemma continuous_recKOn (hL : L ≤ KAb K) : Continuous (recKOn hL) :=
  (InfiniteGalois.restrictNormalHom_continuous (restrict hL)).comp
    (infiniteGlobalArtinMonoidHom K (KAb K)).continuous.inv

/-- Finite relative degree is equivalent to finite action of each full local
kernel and trivial action of all but finitely many of them. -/
theorem finiteOver_rowFields_iff_finite_blockKernel (hL : L ≤ KAb K)
    (hS : ∀ B ∈ S, B = Set.univ ∨ HalfRow B) :
    FiniteOver L (rowFields S) ↔ (∀ v, Finite ((blockKernel S v).map (recKOn hL))) ∧
      ∀ᶠ v in cofinite, (blockKernel S v).map (recKOn hL) = ⊥ :=
  (finiteOver_rowFields_iff_finite_localKernel hL hS).trans
    (finite_map_localKernel_iff_blocks (continuous_recKOn hL) S)

/-- For an upper bound it suffices to bound the action at the exceptional
primes and verify the pointwise field test away from them. -/
theorem finiteOver_rowFields_of_blocks (hL : L ≤ KAb K)
    (hS : ∀ B ∈ S, B = Set.univ ∨ HalfRow B) (s : Finset (Place ℚ))
    (hfin : ∀ v ∈ s, Finite ((blockKernel S v).map (recKOn hL)))
    (hoff : ∀ v ∉ s, ∀ u ∈ blockKernel S v, Fixes (recK K u) L) :
    FiniteOver L (rowFields S) := by
  apply (finiteOver_rowFields_iff_finite_localKernel hL hS).mpr
  refine finite_map_localKernel_of_blocks (continuous_recKOn hL) s hfin fun v hv => ?_
  rw [Subgroup.map_eq_bot_iff]
  exact fun u hu => (recKOn_eq_one_iff hL u).mpr (hoff v hv u hu)

/-- The finite list can be treated by open subgroups, while every element of
every remaining block must fix the given field. -/
theorem finiteOver_rowFields_of_open_blocks (hL : L ≤ KAb K)
    (hS : ∀ B ∈ S, B = Set.univ ∨ HalfRow B) (s : Finset (Place ℚ))
    (hopen : ∀ v ∈ s, IsOpen {u : blockKernel S v | Fixes (recK K u.val) L})
    (hoff : ∀ v ∉ s, ∀ u ∈ blockKernel S v, Fixes (recK K u) L) :
    FiniteOver L (rowFields S) := by
  refine finiteOver_rowFields_of_blocks hL hS s (fun v hv => ?_) hoff
  rw [finite_map_blockKernel_iff_isOpen (continuous_recKOn hL)]
  simpa only [recKOn_eq_one_iff] using hopen v hv

#print axioms finite_archimedean_image
#print axioms map_localKernel_eq_prod
#print axioms finiteOver_rowFields_iff_finite_blockKernel
#print axioms finiteOver_rowFields_of_blocks
#print axioms finiteOver_rowFields_of_open_blocks
end TorsionFields.Geometry
