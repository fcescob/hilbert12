import Research.Geometry.Line
import Mathlib.RingTheory.KrullDimension.PID
import Mathlib.RingTheory.PolynomialAlgebra

noncomputable section
namespace TorsionFields.Geometry.Line
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Polynomial

private lemma scheme_dim (X : Scheme.{0}) : topologicalKrullDim X = Order.krullDim X :=
  Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X))

/-- Coheight in the specialization order can be computed in either chart
containing the point. -/
private lemma dim_of_two_opens {X U V : Scheme.{0}} (f : U ⟶ X) (g : V ⟶ X)
    [IsOpenImmersion f] [IsOpenImmersion g] (h : Set.range f ∪ Set.range g = Set.univ) :
    topologicalKrullDim X = topologicalKrullDim U ⊔ topologicalKrullDim V := by
  refine le_antisymm ?_ (sup_le f.isOpenEmbedding.isInducing.topologicalKrullDim_le
    g.isOpenEmbedding.isInducing.topologicalKrullDim_le)
  rw [scheme_dim X, scheme_dim U, scheme_dim V, Order.krullDim_eq_iSup_coheight]
  refine iSup_le fun x ↦ ?_
  have hx : x ∈ Set.range f ∪ Set.range g := h.symm ▸ Set.mem_univ x
  rcases hx with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · rw [coheight_eq_of_isOpenImmersion f]
    exact le_sup_of_le_left (Order.coheight_le_krullDim y)
  · rw [coheight_eq_of_isOpenImmersion g]
    exact le_sup_of_le_right (Order.coheight_le_krullDim y)

variable {A R : Type} [CommRing A] [CommRing R]

attribute [local instance] Polynomial.algebra in
private lemma chart_dim (L : Line A) (i : A →+* R) (f : affine A[X] ⟶ L.X)
    (hf : f ≫ L.π = Spec.map (CommRingCat.ofHom Polynomial.C)) :
    topologicalKrullDim (pullback f (pullback.fst L.π (Spec.map (CommRingCat.ofHom i))) : Scheme) =
      ringKrullDim R[X] := by
  let _ : Algebra A R := i.toAlgebra
  have hp := (IsPullback.of_hasPullback f (pullback.fst L.π (Spec.map (CommRingCat.ofHom i)))).paste_vert
    (IsPullback.of_hasPullback L.π (Spec.map (CommRingCat.ofHom i)))
  rw [hf] at hp
  let e := hp.isoIsPullback _ _ (isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_of_isPushout A A[X] R R[X]))
  rw [IsHomeomorph.topologicalKrullDim_eq _ e.hom.homeomorph.isHomeomorph]
  exact PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim R[X]

/-- After arbitrary affine base change the two charts still cover and each
has the dimension of the polynomial ring over the new base. -/
theorem baseChange_dim (L : Line A) (i : A →+* R) :
    topologicalKrullDim (pullback L.π (Spec.map (CommRingCat.ofHom i)) : Scheme) =
      ringKrullDim R[X] := by
  let p := pullback.fst L.π (Spec.map (CommRingCat.ofHom i))
  have h : Set.range (pullback.snd L.l p) ∪ Set.range (pullback.snd L.r p) = Set.univ := by
    rw [Scheme.Pullback.range_snd, Scheme.Pullback.range_snd, ← Set.preimage_union, L.cover,
      Set.preimage_univ]
  rw [dim_of_two_opens _ _ h, L.chart_dim i L.l L.left, L.chart_dim i L.r L.right, sup_idem]

variable {K : Type} [Field K] [NumberField K]

theorem generic_dim (L : Line (𝓞 K)) :
    topologicalKrullDim (pullback L.π (genericMap K K) : Scheme) = 1 := by
  rw [genericMap, L.baseChange_dim]
  exact IsPrincipalIdealRing.ringKrullDim_eq_one _ (Polynomial.not_isField K)

#print axioms baseChange_dim
#print axioms generic_dim

end TorsionFields.Geometry.Line
