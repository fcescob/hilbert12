import Research.Geometry.BranchClosedEnd
import Research.Geometry.BranchCofinite

/-! Degree obstruction at a fixed point of arbitrary positive codimension. -/
noncomputable section
namespace TorsionFields.Geometry.VerticalBranch
open AlgebraicGeometry CategoryTheory IsLocalRing CoprimeLifting Disk

variable {X Y Z : Scheme.{0}}

/-- Over a singleton étale fiber all of the generic degree occurs in the residue
extension, even if the point is not closed or the target is singular. -/
theorem residueDegree_eq_of_etale_singleton {k : Type} [Field k] [CharZero k]
    [IsIntegral X] [IsIntegral Y] (π : Y ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType π]
    (f : X ⟶ Y) [IsFinite f] [IsDominant f] (x : X) {y : Y} (hs : f ⁻¹' {y} = {x})
    {W : Y.Opens} (hy : y ∈ W) (he : Etale (f ∣_ W)) : f.residueDegree x = degree f := by
  classical
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have : Etale ((f ⁻¹ᵁ W).ι ≫ f) := by rw [← morphismRestrict_ι]; infer_instance
  have hst (z : X) (hz : f z = y) :
      (f.stalkMap z).hom.Flat ∧ (f.stalkMap z).hom.FormallyUnramified := by
    let t : (f ⁻¹ᵁ W).toScheme := ⟨z, show f z ∈ W by rwa [hz]⟩
    have h₁ := Flat.stalkMap ((f ⁻¹ᵁ W).ι ≫ f) t
    have h₂ := FormallyUnramified.stalkMap ((f ⁻¹ᵁ W).ι ≫ f) t
    rw [Scheme.Hom.stalkMap_comp] at h₁ h₂
    let d := f.stalkMap ((f ⁻¹ᵁ W).ι t)
    exact ⟨(RingHom.Flat.respectsIso.cancel_right_isIso d ((f ⁻¹ᵁ W).ι.stalkMap t)).mp h₁,
      (RingHom.FormallyUnramified.respectsIso.cancel_right_isIso d ((f ⁻¹ᵁ W).ι.stalkMap t)).mp h₂⟩
  have := isReduced_fiber_of_clear f y fun z hz ↦
    (clear_iff_formallyUnramified π f z).mpr (hst z hz).2
  have h := sum_residueDegree_of_flat f y fun z hz ↦ (hst z hz).1
  have hsingle : (f.finite_preimage_singleton y).toFinset = {x} := by
    ext z
    rw [Set.Finite.mem_toFinset, hs, Finset.mem_singleton, Set.mem_singleton_iff]
  rwa [hsingle, Finset.sum_singleton] at h

section Cover
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {π : X ⟶ Spec (CommRingCat.of O)} {p : O} {Q : ℕ} [IsProper π]
  {f : X ⟶ X} [IsFinite f] {g : Z ⟶ Z} [IsFinite g] [IsDominant g] [IsIntegral Z]

/-- Fixedness cancels the positive vertical weight on the two sides. There is
no height-one hypothesis: the image only needs to be a proper subvariety. -/
theorem residueDegree_lt_of_fixed_cover [IsIntegral X] [Flat π] [IsDominant f]
    (h : Reduces π f p Q) (hp : maximalIdeal O = Ideal.span {p}) (hQ : 1 < Q)
    (i : Z ⟶ X) [IsDominant i] [LocallyQuasiFinite i]
    (hi : ∀ z, 0 < i.residueDegree z) (sq : g ≫ i = i ≫ f)
    (z : Z) (hz : g z = z) (hne : z ≠ genericPoint Z) (hx : π (i z) = (⊥ : PrimeSpectrum O)) :
    g.residueDegree z < degree g := by
  have hne' : i z ≠ genericPoint X := fun e ↦ hne
    ((i.isDiscrete_preimage_singleton _).eq_of_specializes
      ((genericPoint_spec Z).specializes trivial) (map_generic i) e).symm
  have hle := residueDegree_mass_le h hp hQ i sq z hx hne'
  rw [hz, ← degree_lift i (hi _) sq] at hle
  have hl := le_of_mul_le_mul_right hle (mass_pos hp hx (hi z))
  have := residueDegree_pos g z
  omega

/-- Form the horizontal closure over the DVR only after restricting to the
fixed point downstairs. The normalization is needed only on the generic fiber. -/
theorem residueDegree_lt_of_normalized_closure
    (h : Reduces π f p Q) (hp : maximalIdeal O = Ideal.span {p}) (hQ : 1 < Q)
    {u : Y ⟶ Y} [IsFinite u] (j : Y ⟶ X) [IsOpenImmersion j]
    (hj : ∀ t, π (j t) = (⊥ : PrimeSpectrum O)) (sq : u ≫ j = j ≫ f)
    {x : Y} (hu : u x = x) [IsFinite (normalMap (pointClosure x))]
    (z : normalVariety (pointClosure x)) (hz : normalLift (onClosure u hu) z = z)
    (hne : z ≠ genericPoint (normalVariety (pointClosure x))) :
    (normalLift (onClosure u hu)).residueDegree z < degree (normalLift (onClosure u hu)) := by
  have hf : f (j x) = j x := (congrArg (fun m : Y ⟶ X ↦ m x) sq.symm).trans (congrArg j hu)
  have := pointClosure_flat π _ (hj x)
  have := pointClosure_proper π (j x)
  have h' := h.restrict (pointClosureι (j x)) (onClosure f hf) (onClosure_ι f hf)
  let i := normalMap (pointClosure x)
  refine residueDegree_lt_of_fixed_cover h' hp hQ (i ≫ pointClosureMap j x) ?_ ?_ z hz hne ?_
  · intro t
    rw [residueDegree_comp, residueDegree_of_surjectiveOnStalks (pointClosureMap j x), one_mul]
    exact residueDegree_pos i t
  · rw [Category.assoc i, normalLift_normalMap_assoc, closure_square sq hu hf]
  · have he := congrArg (fun m : pointClosure x ⟶ X ↦ m (i z)) (pointClosureMap_ι j x)
    exact (congrArg π he).trans (hj (pointClosureι x (i z)))

end Cover
#print axioms residueDegree_eq_of_etale_singleton
#print axioms residueDegree_lt_of_fixed_cover
#print axioms residueDegree_lt_of_normalized_closure
end TorsionFields.Geometry.VerticalBranch
