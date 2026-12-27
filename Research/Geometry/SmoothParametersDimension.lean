import Research.Geometry.SmoothParametersScheme

/-! The number of formal parameters agrees with the geometric relative dimension. -/
namespace TorsionFields.Geometry.Disk
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u
variable {O : Type u} [CommRing O] {X : Scheme.{u}} {π : X ⟶ Spec (.of O)}

private theorem finrank_stalk_of_standardSmooth {y : X} {V : X.Opens} (hV : IsAffineOpen V)
    (hy : y ∈ V) {e : V ≤ π ⁻¹ᵁ ⊤} {n : ℕ}
    (hf : RingHom.IsStandardSmoothOfRelativeDimension n (π.appLE ⊤ V e).hom) :
    letI := (Spec.preimage (X.fromSpecStalk y ≫ π)).hom.toAlgebra
    Module.finrank (X.presheaf.stalk y) Ω[X.presheaf.stalk y⁄O] = n := by
  let f := (Scheme.ΓSpecIso (.of O)).inv ≫ π.appLE ⊤ V e
  have hf' : RingHom.IsStandardSmoothOfRelativeDimension n f.hom :=
    (RingHom.isStandardSmoothOfRelativeDimension_respectsIso.cancel_left_isIso
      (Scheme.ΓSpecIso (.of O)).inv (π.appLE ⊤ V e)).mpr hf
  have he : Spec.preimage (X.fromSpecStalk y ≫ π) = f ≫ X.presheaf.germ V y hy := by
    rw [← Scheme.SpecMap_stalkMap_fromSpecStalk π, Spec.fromSpecStalk_eq,
      ← Spec.map_comp, Spec.preimage_map]
    simp only [f, Scheme.Hom.appLE, Category.assoc, TopCat.Presheaf.germ_res]
    rw [π.germ_stalkMap ⊤ y trivial]
  let := (Spec.preimage (X.fromSpecStalk y ≫ π)).hom.toAlgebra
  let : Algebra O Γ(X, V) := f.hom.toAlgebra
  let := (X.presheaf.germ V y hy).hom.toAlgebra
  have : IsScalarTower O Γ(X, V) (X.presheaf.stalk y) :=
    IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom he)
  have : IsLocalization.AtPrime (X.presheaf.stalk y) (hV.primeIdealOf ⟨y, hy⟩).asIdeal :=
    hV.isLocalization_stalk ⟨y, hy⟩
  have : Algebra.FormallyEtale Γ(X, V) (X.presheaf.stalk y) :=
    .of_isLocalization (hV.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl
  have : Nontrivial Γ(X, V) := (X.presheaf.germ V y hy).hom.domain_nontrivial
  have : Algebra.IsStandardSmoothOfRelativeDimension n O Γ(X, V) := hf'.toAlgebra n
  have : Algebra.IsStandardSmooth O Γ(X, V) :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth n
  rw [← (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale O Γ(X, V)
    (X.presheaf.stalk y)).finrank_eq, Module.finrank_baseChange]
  exact Module.finrank_eq_of_rank_eq
    (Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential n)

variable [IsLocalRing O]

/-- At a point over the closed point of a local base, the differential rank of
the stalk agrees with the specified relative dimension. -/
theorem finrank_stalk_of_smoothOfRelativeDimension (n : ℕ) [SmoothOfRelativeDimension n π]
    {y : X} (hy : π y = closedPoint O) :
    letI := (Spec.preimage (X.fromSpecStalk y ≫ π)).hom.toAlgebra
    Module.finrank (X.presheaf.stalk y) Ω[X.presheaf.stalk y⁄O] = n := by
  obtain ⟨U, _, V, hV, hyV, e, hf⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := n) (f := π) y
  have hU : U = ⊤ := closed_point_mem_iff.mp (hy ▸ (show π y ∈ U from e hyV))
  subst U
  exact finrank_stalk_of_standardSmooth hV hyV hf

private theorem exists_standardSmooth_at [LocallyOfFinitePresentation π] {y : X}
    (hy : π y = closedPoint O) (hs : y ∈ π.smoothLocus) :
    ∃ (V : X.Opens) (_ : IsAffineOpen V) (_ : y ∈ V) (e : V ≤ π ⁻¹ᵁ ⊤),
      (π.appLE ⊤ V e).hom.IsStandardSmooth := by
  obtain ⟨U, _, V, hV, e, hyV, hf⟩ := exists_smooth_of_formallySmooth_stalk π y hs
  have hU : U = ⊤ := closed_point_mem_iff.mp (hy ▸ (show π y ∈ U from e hyV))
  subst U
  obtain ⟨s, hspan, hl⟩ :=
    (RingHom.locally_iff_isLocalization RingHom.isStandardSmooth_respectsIso _).mp
      hf.locally_isStandardSmooth
  apply iSup_basicOpen_of_span_eq_top at hspan
  have hmem : y ∈ (⨆ i ∈ s, X.basicOpen i) := hspan.symm ▸ hyV
  obtain ⟨r, hr, hyr⟩ : ∃ r ∈ s, y ∈ X.basicOpen r := by simpa using hmem
  refine ⟨X.basicOpen r, hV.basicOpen r, hyr, (X.basicOpen_le r).trans e, ?_⟩
  rw [← π.appLE_map e (homOfLE (X.basicOpen_le r)).op]
  have : IsLocalization.Away r Γ(X, X.basicOpen r) := hV.isLocalization_basicOpen r
  exact hl r hr _

private theorem exists_relativeDimension {A B : Type u} [CommRing A] [CommRing B]
    {f : A →+* B} (hf : f.IsStandardSmooth) :
    ∃ n, RingHom.IsStandardSmoothOfRelativeDimension n f := by
  let := f.toAlgebra
  obtain ⟨_, _, _, _, ⟨P⟩⟩ := hf.toAlgebra.out
  exact ⟨P.dimension, P.isStandardSmoothOfRelativeDimension rfl⟩

/-- The stalk rank at a smooth point is the relative dimension on a neighborhood
of that point. The morphism need not be smooth on the rest of the scheme. -/
theorem exists_smoothAt_relativeDimension [LocallyOfFinitePresentation π] {y : X}
    (hy : π y = closedPoint O) (hs : y ∈ π.smoothLocus) :
    letI := (Spec.preimage (X.fromSpecStalk y ≫ π)).hom.toAlgebra
    ∃ V : X.Opens, y ∈ V ∧
      SmoothOfRelativeDimension (Module.finrank (X.presheaf.stalk y) Ω[X.presheaf.stalk y⁄O])
        (V.ι ≫ π) := by
  obtain ⟨V, hV, hyV, e, hf⟩ := exists_standardSmooth_at hy hs
  obtain ⟨n, hn⟩ := exists_relativeDimension hf
  have h : SmoothOfRelativeDimension n (π.resLE ⊤ V e) := by
    have : IsAffine V.toScheme := hV
    have : IsAffine (⊤ : (Spec (.of O)).Opens).toScheme := isAffineOpen_top _
    rw [HasRingHomProperty.iff_of_isAffine (P := @SmoothOfRelativeDimension n)]
    exact ((RingHom.locally_respectsIso RingHom.isStandardSmoothOfRelativeDimension_respectsIso
      ).arrow_mk_iso_iff (arrowResLEAppIso π ⊤ V e)).mpr
        (RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _ hn)
  refine ⟨V, hyV, ?_⟩
  rw [finrank_stalk_of_standardSmooth hV hyV hn, ← π.resLE_comp_ι e]
  exact smoothOfRelativeDimension_comp n 0 _ _

variable {z : Spec (.of O) ⟶ X}

private theorem section_over_closedPoint (hz : z ≫ π = 𝟙 _) {y : X}
    (hy : z (closedPoint O) = y) : π y = closedPoint O := by
  subst y
  exact congrArg (fun g : Spec (.of O) ⟶ Spec (.of O) ↦ g (closedPoint O)) hz

variable [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O]

/-- At a section in the smooth locus, the number of power series variables is
the relative dimension on an open neighborhood. -/
theorem exists_smoothAt_stalkCompletionEquiv [LocallyOfFinitePresentation π]
    (hz : z ≫ π = 𝟙 _) {y : X} (hy : z (closedPoint O) = y) (hs : y ∈ π.smoothLocus) :
    letI := (Spec.preimage (X.fromSpecStalk y ≫ π)).hom.toAlgebra
    ∃ (n : ℕ) (V : X.Opens), y ∈ V ∧ SmoothOfRelativeDimension n (V.ι ≫ π) ∧
      Nonempty (AdicCompletion (maximalIdeal (X.presheaf.stalk y)) (X.presheaf.stalk y) ≃ₐ[O]
        MvPowerSeries (Fin n) O) := by
  obtain ⟨V, hyV, hV⟩ := exists_smoothAt_relativeDimension (section_over_closedPoint hz hy) hs
  exact ⟨_, V, hyV, hV, nonempty_smoothAt_stalkCompletionEquiv hz hy hs⟩

/-- When the relative dimension is specified, the power series ring can be
indexed directly by `Fin n`. -/
theorem nonempty_stalkCompletionEquiv_of_smoothOfRelativeDimension (n : ℕ)
    [SmoothOfRelativeDimension n π] (hz : z ≫ π = 𝟙 _) {y : X} (hy : z (closedPoint O) = y) :
    letI := (Spec.preimage (X.fromSpecStalk y ≫ π)).hom.toAlgebra
    Nonempty (AdicCompletion (maximalIdeal (X.presheaf.stalk y)) (X.presheaf.stalk y) ≃ₐ[O]
      MvPowerSeries (Fin n) O) := by
  have := SmoothOfRelativeDimension.smooth n π
  have hs : y ∈ π.smoothLocus := by rw [π.smoothLocus_eq_top]; exact Set.mem_univ _
  rw [← finrank_stalk_of_smoothOfRelativeDimension n (section_over_closedPoint hz hy)]
  exact nonempty_smoothAt_stalkCompletionEquiv hz hy hs

#print axioms finrank_stalk_of_smoothOfRelativeDimension
#print axioms exists_smoothAt_relativeDimension
#print axioms exists_smoothAt_stalkCompletionEquiv
#print axioms nonempty_stalkCompletionEquiv_of_smoothOfRelativeDimension
end TorsionFields.Geometry.Disk
