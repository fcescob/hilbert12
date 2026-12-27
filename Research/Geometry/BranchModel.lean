import Research.Geometry.BranchClosureDimension
import Research.Geometry.BranchSpecialWeightSum

/-! Lift the lengths of special components to a finite generic normalization.
No integral normalization and no reducedness of the special fibre are needed. -/
noncomputable section
namespace TorsionFields.Geometry.VerticalBranch
open AlgebraicGeometry CategoryTheory IsLocalRing CoprimeLifting VerticalDegree Disk
open scoped Classical
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {X Z : Scheme.{0}} {π : X ⟶ Spec (CommRingCat.of O)} {p : O} {Q : ℕ}
  {f : X ⟶ X} {g : Z ⟶ Z} [IsProper π] [IsFinite f]

/-- The arithmetic weight of a horizontal point on the finite cover. -/
def mass (π : X ⟶ Spec (CommRingCat.of O)) [IsProper π] (p : O) (i : Z ⟶ X) (x : Z) : ℕ :=
  i.residueDegree x * specialWeight (pointClosureπ π (i x)) p

lemma mass_pos (hp : maximalIdeal O = Ideal.span {p}) {i : Z ⟶ X} {x : Z}
    (hx : π (i x) = (⊥ : PrimeSpectrum O)) (hi : 0 < i.residueDegree x) :
    0 < mass π p i x := by
  have := pointClosure_flat π _ hx
  exact Nat.mul_pos hi (specialWeight_pos _ hp)

section Transformation
variable [IsIntegral X] [IsDominant f] [Flat π]

omit [IsFinite f] in
lemma degree_lift [IsIntegral Z] [IsDominant g] (i : Z ⟶ X) [IsDominant i]
    (hi : 0 < i.residueDegree (genericPoint Z)) (sq : g ≫ i = i ≫ f) : degree g = degree f := by
  have h := congrArg (fun a : Z ⟶ X => a.residueDegree (genericPoint Z)) sq
  rw [residueDegree_comp,residueDegree_comp,map_generic g,map_generic i,
    ← degree_eq_residueDegree_generic f,← degree_eq_residueDegree_generic g,
    mul_comm (degree f)] at h
  exact Nat.eq_of_mul_eq_mul_left hi h

/-- Dimension drops on every proper horizontal subvariety; specializing its
cycle therefore gives at least a factor two of expansion. -/
theorem residueDegree_mass_le (h : Reduces π f p Q) (hp : maximalIdeal O = Ideal.span {p})
    (hQ : 1 < Q) (i : Z ⟶ X) (sq : g ≫ i = i ≫ f) (x : Z)
    (hx : π (i x) = (⊥ : PrimeSpectrum O)) (hne : i x ≠ genericPoint X) :
    2 * g.residueDegree x * mass π p i (g x) ≤ degree f * mass π p i x := by
  have hy : π (f (i x)) = (⊥ : PrimeSpectrum O) := by rw [← Scheme.Hom.comp_apply,h.over,hx]
  have := pointClosure_flat π _ hx
  have := pointClosure_flat π _ hy
  have hs := degree_mul_specialWeight h (pointClosureMap_ι f (i x)) hp
  rw [degree_pointClosureMap] at hs
  have hle : 2 * Q ^ genericDimension (pointClosureπ π (i x)) ≤ Q ^ genericDimension π := by
    have hl := genericDimension_pointClosure_lt π (i x) hx hne
    refine le_trans (Nat.mul_le_mul_right _ hQ) ?_
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by omega) hl
  have hd := congrArg (fun t : Z ⟶ X => t.residueDegree x) sq
  rw [residueDegree_comp,residueDegree_comp] at hd
  have hey : i (g x) = f (i x) := congrArg (fun t : Z ⟶ X => t x) sq
  unfold mass
  rw [congrArg (fun u : X => specialWeight (pointClosureπ π u) p) hey,degree_eq_proper h hp]
  calc
    _ = (2 * (f.residueDegree (i x) * specialWeight (pointClosureπ π (f (i x))) p)) *
        i.residueDegree x := by rw [← mul_assoc, mul_assoc 2, mul_comm (g.residueDegree x), hd]; ring
    _ = (2 * Q ^ genericDimension (pointClosureπ π (i x))) *
        (i.residueDegree x * specialWeight (pointClosureπ π (i x)) p) := by
          rw [show f.residueDegree (i x) * specialWeight (pointClosureπ π (f (i x))) p = _ from hs]
          ring
    _ ≤ _ := Nat.mul_le_mul_right _ hle

end Transformation
#print axioms mass_pos
#print axioms degree_lift
#print axioms residueDegree_mass_le
end TorsionFields.Geometry.VerticalBranch
