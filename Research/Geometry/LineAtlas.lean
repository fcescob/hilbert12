import Research.Geometry.Line
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.Algebra.Polynomial.Laurent

noncomputable section
namespace TorsionFields.Geometry
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open LaurentPolynomial (T invert)

section Gluing
variable {U X Y Z : Scheme.{0}} (f : U ⟶ X) (g : U ⟶ Y)
  [IsOpenImmersion f] [IsOpenImmersion g]

private lemma glue_cover :
    Set.range (pushout.inl f g) ∪ Set.range (pushout.inr f g) = Set.univ := by
  refine Set.eq_univ_of_forall fun x ↦ ?_
  obtain ⟨_ | (_ | _), y, rfl⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective (span f g) x
  · left
    refine ⟨f y, ?_⟩
    rw [← Scheme.Hom.comp_apply]
    exact congrArg (fun (u : U ⟶ pushout f g) ↦ u y) (colimit.w (span f g) WalkingSpan.Hom.fst)
  · exact Or.inl ⟨y, rfl⟩
  · exact Or.inr ⟨y, rfl⟩

-- The pointwise description of the intersection gives a lift of the entire
-- test scheme through the open immersion, not merely a lift of its points.
private lemma glue_eq_iff (a : Z ⟶ X) (b : Z ⟶ Y) :
    a ≫ pushout.inl f g = b ≫ pushout.inr f g ↔ ∃ c : Z ⟶ U, c ≫ f = a ∧ c ≫ g = b := by
  constructor
  · intro h
    have hr : Set.range a ⊆ Set.range f := by
      rintro _ ⟨z, rfl⟩
      have he : pushout.inl f g (a z) = pushout.inr f g (b z) := by
        rw [← Scheme.Hom.comp_apply, h, Scheme.Hom.comp_apply]
      obtain ⟨k, i, j, y, hi, _⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff (span f g)
        (i := WalkingSpan.left) (j := WalkingSpan.right)).mp he
      cases i <;> cases j
      exact ⟨y, hi⟩
    refine ⟨IsOpenImmersion.lift f a hr, IsOpenImmersion.lift_fac .., ?_⟩
    rw [← cancel_mono (pushout.inr f g), Category.assoc, ← pushout.condition,
      IsOpenImmersion.lift_fac_assoc, h]
  · rintro ⟨c, rfl, rfl⟩
    rw [Category.assoc, pushout.condition, Category.assoc]

end Gluing

variable {A R : Type} [CommRing A] [CommRing R]

private lemma chart_eq (u : CommRingCat.of (LaurentPolynomial A) ⟶ CommRingCat.of R)
    (v : A[X] →+* LaurentPolynomial A) (i : A →+* R) (s : R) :
    Spec.map u ≫ Spec.map (CommRingCat.ofHom v) = polyPoint i s ↔
      (∀ a, u.hom (v (C a)) = i a) ∧ u.hom (v X) = s := by
  rw [← Spec.map_comp, polyPoint, Spec.map_injective.eq_iff, CommRingCat.hom_ext_iff,
    CommRingCat.hom_comp, CommRingCat.hom_ofHom, CommRingCat.hom_ofHom]
  constructor
  · intro e
    exact ⟨fun a ↦ by simpa using DFunLike.congr_fun e (C a), by simpa using DFunLike.congr_fun e X⟩
  · rintro ⟨hc, hx⟩
    exact Polynomial.ringHom_ext (by simpa) (by simpa)

private abbrev reciprocal (A : Type) [CommRing A] : A[X] →+* LaurentPolynomial A :=
  (invert (R := A)).toRingEquiv.toRingHom.comp toLaurent

private lemma laurent_cross (i : A →+* R) (s t : R) :
    (∃ c : affine R ⟶ affine (LaurentPolynomial A),
      c ≫ Spec.map (CommRingCat.ofHom toLaurent) = polyPoint i s ∧
      c ≫ Spec.map (CommRingCat.ofHom (reciprocal A)) = polyPoint i t) ↔ s * t = 1 := by
  constructor
  · rintro ⟨c, hs, ht⟩
    obtain ⟨u, rfl⟩ := Spec.map_surjective c
    have us : u.hom (T 1) = s := by simpa using ((chart_eq ..).mp hs).2
    have ut : u.hom (T (-1)) = t := by simpa [reciprocal] using ((chart_eq ..).mp ht).2
    rw [← us, ← ut, ← map_mul, ← LaurentPolynomial.T_add, add_neg_cancel,
      LaurentPolynomial.T_zero, map_one]
  · intro h
    let x : Rˣ := ⟨s, t, h, (mul_comm _ _).trans h⟩
    refine ⟨Spec.map (CommRingCat.ofHom (LaurentPolynomial.eval₂ i x)), ?_, ?_⟩
    · rw [chart_eq]
      simp [LaurentPolynomial.eval₂_T, x]
    · rw [chart_eq]
      simp [reciprocal, LaurentPolynomial.eval₂_T, x]

/-- Glue two affine lines along the punctured line, using inversion on the second chart. -/
theorem line_exists (A : Type) [CommRing A] [IsDomain A] : Nonempty (Line A) := by
  let f := Spec.map (CommRingCat.ofHom (toLaurent (R := A)))
  let g := Spec.map (CommRingCat.ofHom (reciprocal A))
  let p := Spec.map (CommRingCat.ofHom (C (R := A)))
  have hf : IsOpenImmersion f := IsOpenImmersion.of_isLocalization (S := LaurentPolynomial A) X
  have hg : IsOpenImmersion g := by
    unfold g reciprocal
    rw [CommRingCat.ofHom_comp, Spec.map_comp]
    have : IsIso (CommRingCat.ofHom (invert (R := A)).toRingEquiv.toRingHom) :=
      inferInstanceAs (IsIso (invert (R := A)).toRingEquiv.toCommRingCatIso.hom)
    infer_instance
  have hp : f ≫ p = g ≫ p := by
    unfold f g p
    rw [← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    exact CommRingCat.hom_ext (RingHom.ext fun a ↦ by simp [reciprocal])
  refine ⟨{ X := pushout f g
            π := pushout.desc p p hp
            l := pushout.inl f g
            r := pushout.inr f g
            left := pushout.inl_desc ..
            right := pushout.inr_desc ..
            cover := glue_cover f g
            cross := ?_ }⟩
  intro R _ i s t
  exact (glue_eq_iff f g _ _).trans (laurent_cross i s t)

#print axioms line_exists
end TorsionFields.Geometry
