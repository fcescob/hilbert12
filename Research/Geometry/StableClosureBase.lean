import Research.Geometry.Base
import Mathlib.RingTheory.Flat.TorsionFree

/-! Reduced closures of invariant subsets over the generic point.  Flatness
is proved before imposing any properness or finiteness hypotheses. -/
noncomputable section
namespace TorsionFields.Geometry
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open NumberField
open scoped nonZeroDivisors

namespace StableClosure
open Scheme.IdealSheafData

variable {R : Type} [CommRing R] [IsDedekindDomain R]

/-- A torsion section vanishes on the dense set of primes over zero, so is
nilpotent, hence zero.  This also works for the empty affine chart. -/
private lemma flat_ring_of_dense_generic {A : Type} [CommRing A] [_root_.IsReduced A]
    (f : R →+* A) (h : Dense (PrimeSpectrum.comap f ⁻¹' {⊥})) : f.Flat := by
  let := f.toAlgebra
  change Module.Flat R A
  rw [IsDedekindDomain.flat_iff_torsion_eq_bot, eq_bot_iff]
  rintro m ⟨⟨r, hr⟩, hm⟩
  change f r * m = 0 at hm
  change m = 0
  apply (isReduced_iff A).mp inferInstance m
  apply (PrimeSpectrum.basicOpen_eq_bot_iff m).mp
  apply eq_bot_iff.mpr
  intro x hx
  obtain ⟨p, hp, he⟩ := h.inter_open_nonempty _ (PrimeSpectrum.basicOpen m).isOpen ⟨x, hx⟩
  have hfr := (p.isPrime.mem_or_mem (show f r * m ∈ p.asIdeal by rw [hm]; exact p.asIdeal.zero_mem)).resolve_right
    ((PrimeSpectrum.mem_basicOpen m p).mp hp)
  change PrimeSpectrum.comap f p = ⊥ at he
  change r ∈ (PrimeSpectrum.comap f p).asIdeal at hfr
  rw [he, PrimeSpectrum.asIdeal_bot, Ideal.mem_bot] at hfr
  exact False.elim (nonZeroDivisors.ne_zero hr hfr)

set_option backward.isDefEq.respectTransparency false in
/-- Over a Dedekind domain, a reduced scheme with dense generic fiber is flat. -/
theorem flat_of_dense_generic {X : Scheme.{0}} [AlgebraicGeometry.IsReduced X]
    (π : X ⟶ Spec (CommRingCat.of R)) (h : Dense (π ⁻¹' {(⊥ : PrimeSpectrum R)})) : Flat π := by
  refine (IsZariskiLocalAtSource.iff_of_openCover X.affineCover).mpr fun i ↦ ?_
  have hi : Dense ((X.affineCover.f i ≫ π) ⁻¹' {(⊥ : PrimeSpectrum R)}) :=
    h.preimage (X.affineCover.f i).isOpenEmbedding.isOpenMap
  have hr := isReduced_of_isOpenImmersion (X.affineCover.f i)
  have := (affine_isReduced_iff _).mp hr
  obtain ⟨f, hf⟩ := Spec.map_surjective (X.affineCover.f i ≫ π)
  rw [← hf] at hi ⊢
  exact Flat.SpecMap_iff.mpr (flat_ring_of_dense_generic f.hom hi)

variable {X Y Z : Scheme.{0}}

/-- The radical on each affine chart yields the reduced induced structure. -/
theorem reduced_vanishingIdeal (T : Closeds X) :
    AlgebraicGeometry.IsReduced (vanishingIdeal T).subscheme := by
  rw [AlgebraicGeometry.IsReduced.iff_of_openCover _ (vanishingIdeal T).subschemeCover.openCover]
  intro U
  change X.affineOpens at U
  change AlgebraicGeometry.IsReduced (Spec (CommRingCat.of (Γ(X, U) ⧸ (vanishingIdeal T).ideal U)))
  rw [affine_isReduced_iff]
  exact (Ideal.isRadical_iff_quotient_reduced _).mp (PrimeSpectrum.isRadical_vanishingIdeal _)

/-- Any map from a reduced scheme whose image lies in a closed subscheme
factors through it: its pullback is a surjective closed immersion. -/
theorem exists_lift [AlgebraicGeometry.IsReduced Z] (i : X ⟶ Y) [IsClosedImmersion i]
    (g : Z ⟶ Y) (h : Set.range g ⊆ Set.range i) : ∃ f : Z ⟶ X, f ≫ i = g := by
  have : Surjective (pullback.fst g i) := by
    apply (surjective_iff _).mpr
    intro z
    obtain ⟨x, hx⟩ := h (Set.mem_range_self z)
    obtain ⟨w, hw, _⟩ := Scheme.Pullback.exists_preimage_pullback (f := g) (g := i) z x hx.symm
    exact ⟨w, hw⟩
  have := isIso_of_isClosedImmersion_of_surjective (pullback.fst g i)
  exact ⟨inv (pullback.fst g i) ≫ pullback.snd g i, by
    rw [Category.assoc, ← pullback.condition, IsIso.inv_hom_id_assoc]⟩

/-- Every subset over the generic point has flat reduced closure. -/
theorem flat_closure (π : X ⟶ Spec (CommRingCat.of R)) (S : Set X)
    (hη : S ⊆ π ⁻¹' {(⊥ : PrimeSpectrum R)}) :
    Flat ((vanishingIdeal (Closeds.closure S)).subschemeι ≫ π) := by
  let i := (vanishingIdeal (Closeds.closure S)).subschemeι
  have := reduced_vanishingIdeal (Closeds.closure S)
  have hr : Set.range i = closure S :=
    (range_subschemeι _).trans (coe_support_vanishingIdeal (Closeds.closure S))
  refine flat_of_dense_generic _ (i.isEmbedding.isInducing.dense_iff.mpr fun x ↦ ?_)
  refine closure_mono ?_ (hr.le (Set.mem_range_self x))
  intro y hy
  obtain ⟨z, rfl⟩ := hr.ge (subset_closure hy)
  exact ⟨z, hη hy, rfl⟩

#print axioms flat_of_dense_generic
#print axioms flat_closure
#print axioms exists_lift
end StableClosure

variable {K : Type} [Field K] [NumberField K]

omit [NumberField K] in
/-- Restrict the full functor-of-points congruence, including nonreduced tests. -/
theorem FrobeniusAt.restrict {X Z : Scheme.{0}} {π : X ⟶ Base K} {ψ : X ⟶ X} {v : Place K}
    (h : FrobeniusAt π ψ v) (i : Z ⟶ X) [Mono i] (φ : Z ⟶ Z) (he : φ ≫ i = i ≫ ψ) :
    FrobeniusAt (i ≫ π) φ v := by
  intro R _ r hr F hF P hP
  apply (cancel_mono i).mp
  rw [Category.assoc, he, ← Category.assoc, Category.assoc (Spec.map _)]
  exact h R r hr F hF (P ≫ i) (by rw [Category.assoc, hP])

namespace Model
open Scheme.IdealSheafData

/-- An equivariant closed immersion of actual integral models. -/
structure ClosedSubsystem (Y : Model K) where
  model : Model K
  ι : model.X ⟶ Y.X
  [immersion : IsClosedImmersion ι]
  «over» : ι ≫ Y.π = model.π
  equivariant : ∀ a, model.ψ a ≫ ι = ι ≫ Y.ψ a

attribute [instance] ClosedSubsystem.immersion

instance ClosedSubsystem.proper {Y : Model K} [IsProper Y.π] (j : Y.ClosedSubsystem) :
    IsProper j.model.π := by
  rw [← j.over]
  infer_instance

variable (Y : Model K)

/-- Restriction to any invariant reduced closed subscheme that is flat over the base. -/
def restrictClosed {Z : Scheme.{0}} [AlgebraicGeometry.IsReduced Z]
    (i : Z ⟶ Y.X) [IsClosedImmersion i] (hflat : Flat (i ≫ Y.π))
    (hs : ∀ a, Set.MapsTo (Y.ψ a) (Set.range i) (Set.range i)) : Y.ClosedSubsystem := by
  have lift (a : Id K) : ∃ φ : Z ⟶ Z, φ ≫ i = i ≫ Y.ψ a :=
    StableClosure.exists_lift i (i ≫ Y.ψ a) (by
      rintro _ ⟨z, rfl⟩
      exact hs a (Set.mem_range_self z))
  let φ := fun a ↦ (lift a).choose
  have hφ (a) : φ a ≫ i = i ≫ Y.ψ a := (lift a).choose_spec
  exact {
    model := {
      X := Z
      π := i ≫ Y.π
      flat := hflat
      ψ := φ
      «over» a := by rw [← Category.assoc, hφ, Category.assoc, Y.over]
      one := (cancel_mono i).mp (by rw [hφ, Y.one, Category.comp_id, Category.id_comp])
      mul a b := (cancel_mono i).mp (by
        rw [hφ, Y.mul, Category.assoc, hφ, ← Category.assoc (φ a), hφ, Category.assoc])
      frobenius v := (Y.frobenius v).restrict i _ (hφ _) }
    ι := i
    immersion := (inferInstance : IsClosedImmersion i)
    «over» := rfl
    equivariant := hφ }

variable (S : Set Y.X) (hη : S ⊆ Y.π ⁻¹' {(⊥ : PrimeSpectrum (𝓞 K))})
  (hs : ∀ a, Set.MapsTo (Y.ψ a) S S)

/-- The reduced closure of an arbitrary invariant set of generic-fiber points.
The set need not be closed, nonempty, or a union of components. -/
def stableClosure : Y.ClosedSubsystem := by
  have := StableClosure.reduced_vanishingIdeal (Closeds.closure S)
  refine Y.restrictClosed _ (StableClosure.flat_closure Y.π S hη) ?_
  intro a
  rw [range_subschemeι, coe_support_vanishingIdeal]
  exact (hs a).closure (Y.ψ a).continuous

instance stableClosure_reduced : AlgebraicGeometry.IsReduced (Y.stableClosure S hη hs).model.X :=
  StableClosure.reduced_vanishingIdeal (Closeds.closure S)

theorem range_stableClosure : Set.range (Y.stableClosure S hη hs).ι = closure S :=
  (range_subschemeι _).trans (coe_support_vanishingIdeal (Closeds.closure S))

#print axioms stableClosure
#print axioms stableClosure_reduced
#print axioms range_stableClosure
#print axioms ClosedSubsystem.proper
end Model
end TorsionFields.Geometry
