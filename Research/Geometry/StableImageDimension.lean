import Research.Geometry.Base
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.TensorProduct.MvPolynomial

noncomputable section
namespace TorsionFields.Geometry.StableImage
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology

variable {X Y : Scheme.{0}}

/-- Comparable points in a discrete fiber coincide. -/
lemma strictMono_of_finite (f : X ⟶ Y) [IsFinite f] : StrictMono f := by
  intro x y h
  have hs := Scheme.le_iff_specializes.mp h.le
  have hmap := hs.map f.continuous
  refine lt_iff_le_not_ge.mpr ⟨Scheme.le_iff_specializes.mpr hmap, fun h' ↦ ?_⟩
  have e := ((Scheme.le_iff_specializes.mp h').antisymm hmap).eq
  exact h.ne ((f.isDiscrete_preimage_singleton (f y)).eq_of_specializes hs rfl e).symm

/-- Height in the scheme order counts specializations. The closed map property
lifts each such step, while discreteness of fibers prevents collapse. -/
lemma height_finite (f : X ⟶ Y) [IsFinite f] (x : X) :
    Order.height x = Order.height (f x) := by
  apply Order.height_eq_of_strictMono _ (strictMono_of_finite f)
  intro a b h
  obtain ⟨z, hz, he⟩ := f.isClosedMap.specializingMap (Scheme.le_iff_specializes.mp h.le)
  refine ⟨z, lt_iff_le_not_ge.mpr ⟨Scheme.le_iff_specializes.mpr hz, fun hz' ↦ ?_⟩, he⟩
  exact h.not_ge (he ▸ Scheme.le_iff_specializes.mpr ((Scheme.le_iff_specializes.mp hz').map f.continuous))

private lemma scheme_dim (X : Scheme.{0}) : topologicalKrullDim X = Order.krullDim X :=
  Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X))

lemma closed_dim {S : Set X} (hS : IsClosed S) :
    topologicalKrullDim S = ⨆ x : S, (Order.height x.val : WithBot ℕ∞) := by
  have : QuasiSober S := hS.isClosedEmbedding_subtypeVal.quasiSober
  have e : topologicalKrullDim S = @Order.krullDim S (specializationPreorder S) :=
    @Order.krullDim_eq_of_orderIso (IrreducibleCloseds S) S _ (specializationPreorder S)
      (irreducibleSetEquivPoints (α := S))
  rw [specializationPreorder_subtype] at e
  rw [e, Order.krullDim_eq_iSup_height]
  refine iSup_congr fun x ↦ congrArg _ (Order.height_eq_of_strictMono (Subtype.val : S → X)
    (fun _ _ h ↦ h) ?_ x)
  intro a b h
  exact ⟨⟨b, (Scheme.le_iff_specializes.mp h.le).mem_closed hS a.property⟩, h, rfl⟩

/-- A finite morphism preserves dimension on every closed subset. -/
theorem dim_image (f : X ⟶ Y) [IsFinite f] {S : Set X} (hS : IsClosed S) :
    topologicalKrullDim (f '' S) = topologicalKrullDim S := by
  rw [closed_dim (f.isClosedMap _ hS), closed_dim hS]
  refine le_antisymm (iSup_le ?_) (iSup_le ?_)
  · rintro ⟨_, x, hx, rfl⟩
    exact le_iSup_of_le (⟨x, hx⟩ : S) (by simp only [height_finite f x, le_refl])
  · intro x
    exact le_iSup_of_le (⟨f x, x, x.property, rfl⟩ : f '' S)
      (by simp only [height_finite f x, le_refl])

theorem dim_range (f : X ⟶ Y) [IsFinite f] :
    topologicalKrullDim (Set.range f) = topologicalKrullDim X := by
  rw [closed_dim f.isClosedMap.isClosed_range, scheme_dim, Order.krullDim_eq_iSup_height]
  refine le_antisymm (iSup_le ?_) (iSup_le ?_)
  · rintro ⟨_, x, rfl⟩
    exact le_iSup_of_le x (by simp only [height_finite f x, le_refl])
  · intro x
    exact le_iSup_of_le (⟨f x, x, rfl⟩ : Set.range f)
      (by simp only [height_finite f x, le_refl])

private lemma finite_surjective_dim (f : X ⟶ Y) [IsFinite f] [Surjective f] :
    topologicalKrullDim X = topologicalKrullDim Y := by
  rw [← dim_range f, Set.range_eq_univ.mpr f.surjective]
  exact IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ Y).isHomeomorph

section BaseChange
variable {k : Type} [Field k] (F : Type) [Field F] [Algebra k F]

abbrev fieldMap (k F : Type) [Field k] [Field F] [Algebra k F] :=
  Spec.map (CommRingCat.ofHom (algebraMap k F))

attribute [local instance] MvPolynomial.algebraMvPolynomial in
private lemma polynomial_baseChange (n : ℕ) :
    let p := Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin n) k)))
    topologicalKrullDim (pullback p (fieldMap k F) : Scheme) =
      topologicalKrullDim (Spec (CommRingCat.of (MvPolynomial (Fin n) k))) := by
  intro p
  let e := (IsPullback.of_hasPullback p (fieldMap k F)).isoIsPullback _ _
    (isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_of_isPushout k
      (MvPolynomial (Fin n) k) F (MvPolynomial (Fin n) F)))
  rw [IsHomeomorph.topologicalKrullDim_eq _ e.hom.homeomorph.isHomeomorph]
  change topologicalKrullDim (PrimeSpectrum (MvPolynomial (Fin n) F)) =
    topologicalKrullDim (PrimeSpectrum (MvPolynomial (Fin n) k))
  simp only [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]

/-- Noether normalization gives a finite surjection onto affine space, and
that same surjection remains finite and surjective after extending scalars. -/
private lemma affine_baseChange {R : CommRingCat.{0}}
    (t : Spec R ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType t] (x : Spec R) :
    topologicalKrullDim (pullback t (fieldMap k F) : Scheme) = topologicalKrullDim (Spec R) := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective t
  let : Algebra k R := φ.hom.toAlgebra
  have : Nontrivial R := (x : PrimeSpectrum R).nontrivial
  have : Algebra.FiniteType k R :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (φ := φ)).mp inferInstance
  obtain ⟨n, g, hg, hfin⟩ := exists_finite_inj_algHom_of_fg k R
  let i := Spec.map (CommRingCat.ofHom g.toRingHom)
  let p := Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin n) k)))
  have : IsFinite i := (IsFinite.SpecMap_iff _).mpr hfin
  have : Surjective i := ⟨(RingHom.Finite.to_isIntegral hfin).comap_surjective hg⟩
  have he : i ≫ p = Spec.map φ := by
    unfold i p
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext g.commutes))
  let e := pullbackRightPullbackFstIso p (fieldMap k F) i
  rw [← he, ← IsHomeomorph.topologicalKrullDim_eq _ e.hom.homeomorph.isHomeomorph,
    finite_surjective_dim (pullback.snd i (pullback.fst p (fieldMap k F)))]
  exact (polynomial_baseChange (k := k) F n).trans (finite_surjective_dim i).symm

private lemma coheight_le_dim_of_chart {U : Scheme.{0}} (f : U ⟶ X) [IsOpenImmersion f]
    {x : X} (hx : x ∈ Set.range f) : (Order.coheight x : WithBot ℕ∞) ≤ topologicalKrullDim U := by
  obtain ⟨y, rfl⟩ := hx
  rw [scheme_dim, coheight_eq_of_isOpenImmersion f]
  exact Order.coheight_le_krullDim y

/-- Dimension of a locally finite type scheme over a field does not change
under an arbitrary field extension. -/
theorem dim_baseChange (t : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType t] :
    topologicalKrullDim (pullback t (fieldMap k F) : Scheme) = topologicalKrullDim X := by
  let p := pullback.fst t (fieldMap k F)
  have chart (i : X.affineCover.I₀) (x : X.affineCover.X i) :
      topologicalKrullDim (pullback (X.affineCover.f i) p : Scheme) =
        topologicalKrullDim (X.affineCover.X i) := by
    let e := pullbackRightPullbackFstIso t (fieldMap k F) (X.affineCover.f i)
    rw [IsHomeomorph.topologicalKrullDim_eq _ e.hom.homeomorph.isHomeomorph]
    exact @affine_baseChange k _ F _ _ _ (X.affineCover.f i ≫ t)
      (locallyOfFiniteType_comp (X.affineCover.f i) t) x
  apply le_antisymm
  · rw [scheme_dim, Order.krullDim_eq_iSup_coheight]
    refine iSup_le fun x ↦ ?_
    obtain ⟨i, y, hy⟩ := X.affineCover.exists_eq (p x)
    have hx : x ∈ Set.range (pullback.snd (X.affineCover.f i) p) := by
      rw [Scheme.Pullback.range_snd]
      exact ⟨y, hy⟩
    exact (coheight_le_dim_of_chart _ hx).trans ((chart i y).le.trans
      (X.affineCover.f i).isOpenEmbedding.isInducing.topologicalKrullDim_le)
  · rw [scheme_dim, Order.krullDim_eq_iSup_coheight]
    refine iSup_le fun x ↦ ?_
    obtain ⟨i, y, hy⟩ := X.affineCover.exists_eq x
    exact (coheight_le_dim_of_chart (X.affineCover.f i) ⟨y, hy⟩).trans ((chart i y).ge.trans
      (pullback.snd (X.affineCover.f i) p).isOpenEmbedding.isInducing.topologicalKrullDim_le)

end BaseChange

#print axioms dim_image
#print axioms dim_range
#print axioms dim_baseChange
end TorsionFields.Geometry.StableImage
