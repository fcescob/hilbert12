import Research.Geometry.SliceBase
import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-! Pull back smooth and étale neighborhoods on arithmetic slices. -/
namespace TorsionFields.Geometry.Model
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

private lemma neighborhood_of_isPullback {X Y S T : Scheme.{0}} {i : X ⟶ Y} {g : X ⟶ T}
    {f : Y ⟶ S} {j : T ⟶ S} {P : MorphismProperty Scheme.{0}} [P.IsStableUnderBaseChange]
    (sq : IsPullback i g f j) (t : X) (h : ∃ U : Y.Opens, i t ∈ U ∧ P (U.ι ≫ f)) :
    ∃ W : X.Opens, t ∈ W ∧ P (W.ι ≫ g) := by
  obtain ⟨U, ht, hU⟩ := h
  exact ⟨i ⁻¹ᵁ U, ht, MorphismProperty.of_isPullback
    ((isPullback_morphismRestrict i U).paste_vert sq) hU⟩

variable {K : Type} [Field K] [NumberField K] (Y : Model K) {T : Scheme.{0}}
  (g : T ⟶ Base K) {x y : Y.genericFiber} {a : Id K}

theorem sliceMap_etale_neighborhood (ha : Y.genericEnd a x = y) (t : Y.sliceFiber g x)
    (h : ∃ U : (Y.slice x).Opens, pullback.fst (Y.sliceBase x) g t ∈ U ∧
      Etale (U.ι ≫ Y.sliceArrow ha)) :
    ∃ W : (Y.sliceFiber g x).Opens, t ∈ W ∧ Etale (W.ι ≫ Y.sliceMap g ha) :=
  neighborhood_of_isPullback (P := @Etale) (Y.sliceMap_square g ha) t h

theorem sliceFiber_smooth_neighborhood (t : Y.sliceFiber g x)
    (h : ∃ U : (Y.slice x).Opens, pullback.fst (Y.sliceBase x) g t ∈ U ∧
      Smooth (U.ι ≫ Y.sliceBase x)) :
    ∃ W : (Y.sliceFiber g x).Opens, t ∈ W ∧ Smooth (W.ι ≫ pullback.snd (Y.sliceBase x) g) :=
  neighborhood_of_isPullback (P := @Smooth) (.of_hasPullback (Y.sliceBase x) g) t h

#print axioms sliceMap_etale_neighborhood
#print axioms sliceFiber_smooth_neighborhood
end TorsionFields.Geometry.Model
