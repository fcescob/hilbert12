import Research.Geometry.FiniteOrbitDense
import Research.Geometry.UniformModelOpenBase
import Research.Geometry.TangentMatrix
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.RingTheory.Unramified.LocalStructure

/-! Positive tangent rank on the arithmetic model near a positive-dimensional
generic component, and finite-orbit points on that open. -/
noncomputable section
namespace TorsionFields.Geometry.Model
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField IsLocalRing TopologicalSpace

variable {K : Type} [Field K] [NumberField K] (Y : Model K)

/-- A positive-dimensional generic fiber has a component whose generic point
is not isolated, even in the presence of zero-dimensional components. -/
theorem exists_nonisolated_genericPoint (hd : 0 < Y.dim) :
    ∃ x ∈ genericPoints (Y.geometricFiber K), ¬ IsOpen ({x} : Set (Y.geometricFiber K)) := by
  have : JacobsonSpace (Y.geometricFiber K) :=
    LocallyOfFiniteType.jacobsonSpace (pullback.snd Y.π (genericMap K K))
  by_contra! h
  have : DiscreteTopology (Y.geometricFiber K) := by
    apply discreteTopology_iff_isOpen_singleton.mpr
    intro x
    let C : irreducibleComponents (Y.geometricFiber K) :=
      ⟨_, irreducibleComponent_mem_irreducibleComponents x⟩
    let y := genericPoints.ofComponent C
    have ho := h y.val y.property
    obtain ⟨z, hz, hc⟩ := nonempty_inter_closedPoints (Set.singleton_nonempty y.val) ho.isLocallyClosed
    have hc' : IsClosed {y.val} := (show z = y.val from hz) ▸ (show IsClosed {z} from hc)
    have hx : x ∈ closure {y.val} := (genericPoints.isGenericPoint_ofComponent C).def.ge
      mem_irreducibleComponent
    rw [hc'.closure_eq] at hx
    rwa [show x = y.val from hx]
  exact hd.not_ge (topologicalKrullDim_zero_of_discreteTopology (Y.geometricFiber K))

omit [NumberField K] in
private theorem discrete_of_etale {Z : Scheme.{0}} (f : Z ⟶ Spec (.of K)) [Etale f] :
    DiscreteTopology Z := by
  have : LocallyQuasiFinite f := by
    constructor
    intro U hU V hV e
    let := (f.appLE U V e).hom.toAlgebra
    have := (f.etale_appLE hU hV e).toAlgebra
    exact inferInstanceAs (Algebra.QuasiFinite Γ(Spec (.of K), U) Γ(Z, V))
  have := IsLocallyArtinian.of_locallyQuasiFinite f
  infer_instance

private theorem isolated_of_etale_open {V : Y.X.Opens} [Etale (V.ι ≫ Y.π)]
    {x : Y.geometricFiber K} (hx : pullback.fst Y.π (genericMap K K) x ∈ V) :
    IsOpen ({x} : Set (Y.geometricFiber K)) := by
  let g := genericMap K K
  let j := pullback.snd V.ι (pullback.fst Y.π g)
  have : Etale (j ≫ pullback.snd Y.π g) := by
    rw [show j = _ from rfl, ← pullbackRightPullbackFstIso_hom_snd]
    infer_instance
  have := discrete_of_etale (j ≫ pullback.snd Y.π g)
  obtain ⟨a, ha⟩ := V.range_ι.ge hx
  obtain ⟨z, -, hz⟩ := Scheme.Pullback.exists_preimage_pullback (f := V.ι)
    (g := pullback.fst Y.π g) a x ha
  have ho := j.isOpenEmbedding.isOpenMap {z} (isOpen_discrete _)
  rwa [Set.image_singleton, show j z = x from hz] at ho

private theorem exists_standardSmooth_at {y : Y.X} (h : y ∈ Y.π.smoothLocus) :
    ∃ (U : (Base K).Opens) (_ : IsAffineOpen U) (V : Y.X.Opens) (_ : IsAffineOpen V)
      (_ : y ∈ V) (e : V ≤ Y.π ⁻¹ᵁ U) (n : ℕ),
      RingHom.IsStandardSmoothOfRelativeDimension n (Y.π.appLE U V e).hom := by
  obtain ⟨U, hU, V, hV, e, hy, hf⟩ := exists_smooth_of_formallySmooth_stalk Y.π y h
  obtain ⟨s, hspan, hl⟩ :=
    (RingHom.locally_iff_isLocalization RingHom.isStandardSmooth_respectsIso _).mp
      hf.locally_isStandardSmooth
  apply iSup_basicOpen_of_span_eq_top at hspan
  have hmem : y ∈ (⨆ i ∈ s, Y.X.basicOpen i) := hspan.symm ▸ hy
  obtain ⟨r, hr, hyr⟩ : ∃ r ∈ s, y ∈ Y.X.basicOpen r := by simpa using hmem
  refine ⟨U, hU, Y.X.basicOpen r, hV.basicOpen r, hyr, (Y.X.basicOpen_le r).trans e, ?_⟩
  rw [← Y.π.appLE_map e (homOfLE (Y.X.basicOpen_le r)).op]
  have : IsLocalization.Away r Γ(Y.X, Y.X.basicOpen r) := hV.isLocalization_basicOpen r
  have hs : (Y.π.appLE U V e ≫ Y.X.presheaf.map (homOfLE (Y.X.basicOpen_le r)).op).hom.IsStandardSmooth :=
    hl r hr _
  let := (Y.π.appLE U V e ≫ Y.X.presheaf.map (homOfLE (Y.X.basicOpen_le r)).op).hom.toAlgebra
  obtain ⟨_, _, _, _, ⟨P⟩⟩ := hs.toAlgebra.out
  exact ⟨P.dimension, P.isStandardSmoothOfRelativeDimension rfl⟩

variable [IsReduced Y.X]

/-- On one open containing the chosen component's generic point, every field
point has the same positive tangent dimension, including after field extension. -/
theorem exists_positive_tangent_open_at {x : Y.geometricFiber K}
    (hx : x ∈ genericPoints (Y.geometricFiber K)) (hne : ¬ IsOpen ({x} : Set (Y.geometricFiber K))) :
    ∃ (V : Y.X.Opens) (n : ℕ), pullback.fst Y.π (genericMap K K) x ∈ V ∧ 0 < n ∧
      SmoothOfRelativeDimension n (V.ι ≫ Y.π) ∧
      ∀ {D : Type} [Field D] [Algebra K D] (P : Y.Pt D), Y.tangentPoint P ∈ V →
        Module.finrank D (Y.TangentSpace P) = n := by
  obtain ⟨U, hU, V, hV, hy, e, n, hf⟩ := Y.exists_standardSmooth_at
    (Y.genericPoint_mem_model_smoothLocus hx)
  have hres : SmoothOfRelativeDimension n (Y.π.resLE U V e) := by
    have : IsAffine V.toScheme := hV
    have : IsAffine U.toScheme := hU
    rw [HasRingHomProperty.iff_of_isAffine (P := @SmoothOfRelativeDimension n)]
    exact ((RingHom.locally_respectsIso RingHom.isStandardSmoothOfRelativeDimension_respectsIso
      ).arrow_mk_iso_iff (arrowResLEAppIso Y.π U V e)).mpr
        (RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _ hf)
  have hsm : SmoothOfRelativeDimension n (V.ι ≫ Y.π) := by
    rw [← Y.π.resLE_comp_ι e]
    exact smoothOfRelativeDimension_comp n 0 _ _
  refine ⟨V, n, hy, Nat.pos_of_ne_zero ?_, hsm, fun P hP ↦
    Y.finrank_tangentSpace_of_chart P hU hV hP e hf⟩
  rintro rfl
  have : Etale (V.ι ≫ Y.π) := (Etale.iff_smoothOfRelativeDimension_zero _).mpr hsm
  exact hne (Y.isolated_of_etale_open hy)

theorem exists_positive_tangent_open (hd : 0 < Y.dim) :
    ∃ V : Y.X.Opens, (V : Set Y.X).Nonempty ∧ Smooth (V.ι ≫ Y.π) ∧
      ∀ {D : Type} [Field D] [Algebra K D] (P : Y.Pt D), Y.tangentPoint P ∈ V →
        0 < Module.finrank D (Y.TangentSpace P) := by
  obtain ⟨x, hx, hne⟩ := Y.exists_nonisolated_genericPoint hd
  obtain ⟨V, n, hy, hn, hs, hdim⟩ := Y.exists_positive_tangent_open_at hx hne
  exact ⟨V, ⟨_, hy⟩, SmoothOfRelativeDimension.smooth n _, fun P hP ↦ hn.trans_eq (hdim P hP).symm⟩

theorem exists_finiteOrbit_positive_tangent [Algebra K ℂ] [IsProper Y.π] (hd : 0 < Y.dim) :
    ∃ (V : Y.X.Opens) (P : Y.Pt ℂ), Smooth (V.ι ≫ Y.π) ∧ Y.tangentPoint P ∈ V ∧
      Y.Defined P ∧ Y.FiniteOrbit P ∧ 0 < Module.finrank ℂ (Y.TangentSpace P) := by
  obtain ⟨V, hV, hs, hdim⟩ := Y.exists_positive_tangent_open hd
  obtain ⟨P, hp, hf, hm⟩ := Y.exists_finiteOrbit_in_open V hV
  exact ⟨V, P, hs, hm, hp, hf, hdim P hm⟩

#print axioms exists_nonisolated_genericPoint
#print axioms exists_positive_tangent_open_at
#print axioms exists_positive_tangent_open
#print axioms exists_finiteOrbit_positive_tangent
end TorsionFields.Geometry.Model
