import Research.Geometry.BranchUniform
import Research.Geometry.BranchModel
import Research.Geometry.BranchDegreeSum
import Research.Geometry.NormalVariety

/-! Simultaneous ramification control from a pair of finite Frobenius lifts
on proper DVR models. The positivity comes from scheme-theoretic lengths,
not from a projective embedding, a global volume, or a point count. -/
noncomputable section
namespace TorsionFields.Geometry.VerticalBranch
open AlgebraicGeometry CategoryTheory IsLocalRing CoprimeLifting VerticalDegree Disk
open scoped Classical

variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {X Y Z : Scheme.{0}} {π : X ⟶ Spec (CommRingCat.of O)} {p : O} {Q : ℕ}
  {f : X ⟶ X} {g : Z ⟶ Z} [IsProper π] [Flat π] [IsIntegral X]
  [IsFinite f] [IsDominant f] [IsIntegral Z] [IsLocallyNoetherian Z]
  [IsFinite g] [IsDominant g]

/-- `Z` may be any finite cover of the generic fibre, as long as the
lift acts on this cover and the cover is normal. -/
theorem expands_of_reduces (h : Reduces π f p Q) (hp : maximalIdeal O = Ideal.span {p})
    (hQ : 1 < Q) (hn : ∀ z : Z, IsIntegrallyClosed (Z.presheaf.stalk z))
    (i : Z ⟶ X) [IsDominant i] [LocallyQuasiFinite i]
    (hi : ∀ z : Z, 0 < i.residueDegree z)
    (hx : ∀ z : Z, π (i z) = (⊥ : PrimeSpectrum O)) (sq : g ≫ i = i ≫ f) :
    degree g = Q ^ genericDimension π ∧ Expands g := by
  have hd := degree_lift i (hi _) sq
  have hl := hd.trans (degree_eq_proper h hp)
  refine ⟨hl,mass π p i,fun z _ => mass_pos hp (hx z) (hi z),?_⟩
  intro y hy hb T ht
  have := hy.isDiscreteValuationRing hn
  have hsum := sum_residueDegree_of_clear g y ((notMem_branch_iff hy).mp hb)
  have he : T.filter (fun x => g x = y) = (g.finite_preimage_singleton y).toFinset := by
    ext x
    rw [Finset.mem_filter,Set.Finite.mem_toFinset]
    exact ⟨fun h => h.2,fun e => ⟨ht e,e⟩⟩
  have hpos : 0 < degree g := hl.symm ▸ pow_pos (by omega) _
  rw [he]
  apply le_of_mul_le_mul_left _ hpos
  conv_lhs => rw [← hsum,Finset.sum_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x hxt => ?_
  have hxy : g x = y := (g.finite_preimage_singleton y).mem_toFinset.mp hxt
  have hx' : HeightOne x := (heightOne_map_iff g hn x).mp (hxy ▸ hy)
  have hne : i x ≠ genericPoint X := fun heq => hx'.1
    (((i.isDiscrete_preimage_singleton (genericPoint X)).eq_of_specializes
      ((genericPoint_spec Z).specializes trivial) (map_generic i) heq).symm)
  rw [← hxy,← mul_assoc,mul_comm (g.residueDegree x),hd]
  exact residueDegree_mass_le h hp hQ i sq x (hx x) hne

/-- In particular the normalization only has to be formed over the field. -/
theorem expands_of_generic_cover [IsIntegral Y]
    (h : Reduces π f p Q) (hp : maximalIdeal O = Ideal.span {p}) (hQ : 1 < Q)
    (hn : ∀ z : Z, IsIntegrallyClosed (Z.presheaf.stalk z))
    (i : Z ⟶ Y) [IsDominant i] [IsFinite i]
    (j : Y ⟶ X) [IsDominant j] [IsOpenImmersion j]
    (hx : ∀ y : Y, π (j y) = (⊥ : PrimeSpectrum O))
    (sq : g ≫ i ≫ j = i ≫ j ≫ f) : degree g = Q ^ genericDimension π ∧ Expands g := by
  refine expands_of_reduces h hp hQ hn (i ≫ j) (fun z => ?_) (fun z => hx (i z))
    (by rw [Category.assoc i, sq])
  rw [residueDegree_comp,residueDegree_of_surjectiveOnStalks j,one_mul]
  exact residueDegree_pos i z

#print axioms expands_of_reduces
#print axioms expands_of_generic_cover
end TorsionFields.Geometry.VerticalBranch
