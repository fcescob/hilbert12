import Research.Geometry.SliceBase
import Research.Geometry.SliceOpen

/-! Simultaneous arithmetic neighborhoods for a slice arrow and a return on its image. -/
noncomputable section
namespace TorsionFields.Geometry.Model
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField VerticalBranch CoprimeLifting

variable {K : Type} [Field K] [NumberField K] (Y : Model K)
  {x y : Y.genericFiber} {a b : Id K}

/-- An étale neighborhood for a return gives one for any return power at a
fixed point, without requiring the same neighborhood for every exponent. -/
lemma sliceArrow_etale_open_pow (ha : Y.genericEnd a x = x) {t : Y.slice x}
    (ht : Y.sliceArrow ha t = t)
    (he : ∃ U : (Y.slice x).Opens, t ∈ U ∧ Etale (U.ι ≫ Y.sliceArrow ha))
    (k : ℕ) (hk : Y.genericEnd (a ^ k) x = x) :
    ∃ U : (Y.slice x).Opens, t ∈ U ∧ Etale (U.ι ≫ Y.sliceArrow hk) := by
  rw [Y.sliceArrow_pow ha k hk]
  exact SliceOpen.etale_open_pow _ ht he k

variable [IsProper Y.π]

lemma sliceArrow_etale_open (ha : Y.genericEnd a x = y) :
    ∃ U : (Y.slice x).Opens, _root_.genericPoint (Y.slice x) ∈ U ∧ Etale (U.ι ≫ Y.sliceArrow ha) := by
  have := Y.sliceMap_finite ha
  exact SliceOpen.exists_etale_open (Y.sliceBase x) (Y.sliceBase y) (Y.sliceArrow ha)
    (Y.sliceArrow_over ha) (Y.sliceMap (genericMap K K) ha) (Y.sliceMap_fst _ ha)

/-- Shrink on the ambient generic fiber so that the source arrow is étale
and its image is both smooth over the integers and in the étale locus of
one specified return. The three neighborhoods are on the integer models. -/
theorem exists_slice_open_at (ha : Y.genericEnd a x = y) (hb : Y.genericEnd b y = y) :
    ∃ V : Y.genericFiber.Opens, x ∈ V ∧ ∀ (t : Y.slice x) (u : Y.genericFiber),
      u ∈ V → Y.sliceEmb x t = Y.arithmeticPoint u →
        (∃ U : (Y.slice x).Opens, t ∈ U ∧ Etale (U.ι ≫ Y.sliceArrow ha)) ∧
        (∃ U : (Y.slice y).Opens, Y.sliceArrow ha t ∈ U ∧ Smooth (U.ι ≫ Y.sliceBase y)) ∧
        (∃ U : (Y.slice y).Opens, Y.sliceArrow ha t ∈ U ∧ Etale (U.ι ≫ Y.sliceArrow hb)) := by
  obtain ⟨D, hx, hD⟩ := Y.sliceArrow_etale_open ha
  obtain ⟨S, hy, hS⟩ := SliceOpen.exists_smooth_open (Y.sliceBase y)
  obtain ⟨E, hy', hE⟩ := Y.sliceArrow_etale_open hb
  let W := D ⊓ Y.sliceArrow ha ⁻¹ᵁ (S ⊓ E)
  have hw : _root_.genericPoint (Y.slice x) ∈ W := by
    refine ⟨hx, ?_⟩
    change Y.sliceArrow ha (_root_.genericPoint (Y.slice x)) ∈ S ⊓ E
    rw [map_generic]
    exact ⟨hy, hy'⟩
  obtain ⟨A, hA, e⟩ := (Y.sliceEmb x).isEmbedding.isInducing.isOpen_iff.mp W.isOpen
  let V := pullback.fst Y.π (genericMap K K) ⁻¹ᵁ (⟨A, hA⟩ : Y.X.Opens)
  refine ⟨V, ?_, fun t u hu ht ↦ ?_⟩
  · have hm : Y.sliceEmb x (_root_.genericPoint (Y.slice x)) ∈ A := by
      rw [← Set.mem_preimage, e]
      exact hw
    rwa [pointClosureι_generic] at hm
  · have hm : t ∈ (W : Set (Y.slice x)) := by
      rw [← e, Set.mem_preimage, ht]
      exact hu
    exact ⟨⟨D, hm.1, hD⟩, ⟨S, hm.2.1, hS⟩, ⟨E, hm.2.2, hE⟩⟩

#print axioms sliceArrow_etale_open_pow
#print axioms sliceArrow_etale_open
#print axioms exists_slice_open_at
end TorsionFields.Geometry.Model
