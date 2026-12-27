import Research.Geometry.CMDenseLiftsGeometry
import Research.Geometry.WildEvaluation

/-! From the two generic reciprocity identities to dense integral evaluations
at every place, including wildly ramified reduction. -/
noncomputable section
namespace TorsionFields.Geometry.CMModel.GoodModel
open AlgebraicGeometry CategoryTheory NumberField New IsLocalRing ReturnComparison
open scoped MonoidalCategory

variable {K E : Type} [Field K] [NumberField K] [Algebra K ℂ] [Field E] [CMType E]
  {L : IntermediateField K ℂ} [NumberField L] (G : GoodModel E L L.val.toRingHom)
  {X : Scheme.{0}}

/-- The downstairs action of local units and of one lift of a prime idèle
suffices. Neither the covering map nor the endomorphism needs hypotheses
about a quotient presentation. -/
theorem denseLifts_of_recK (q : G.A.left ⟶ X) (π : X ⟶ Base K) [IsSeparated π]
    (hq : q ≫ π = G.A.hom ≫ sp (algebraMap (𝓞 K) (𝓞 L))) (ψ : X ⟶ X) (v : Place K)
    (hunit : ∀ n : ℕ, n ≠ 0 → n.Coprime (norm v) → ∀ P : 𝟙_ _ ⟶ G.X, n • P = 0 →
      ∀ (γ : Gal(ℂ/K)) (u : (v.adicCompletion K)ˣ), u ∈ (v.adicCompletionIntegers K).units →
        γ.restrictNormal (KAb K) = recK K (IdeleGroup.finitePlaceIdele v u) →
        sp γ.toRingHom ≫ P.left ≫ G.q.left ≫ q = P.left ≫ G.q.left ≫ q)
    (δ : Gal(ℂ/K)) (hδ : δ.restrictNormal (KAb K) = recK K (IdeleGroup.finitePrimeIdele v))
    (hact : ∀ n : ℕ, n ≠ 0 → n.Coprime (norm v) → ∀ P : 𝟙_ _ ⟶ G.X, n • P = 0 →
      (P.left ≫ G.q.left ≫ q) ≫ ψ = sp δ.toRingHom ≫ P.left ≫ G.q.left ≫ q) :
    Wild.DenseLifts G.A.hom q ψ v := by
  apply G.denseLifts_of_evaluates q ψ v
  intro V hV n hn cop P hP z base gen
  have tower : (integerEmbedding V L.val.toRingHom).comp (algebraMap (𝓞 K) (𝓞 L)) =
      integerEmbedding V (algebraMap K ℂ) :=
    RingHom.ext fun x ↦ Subtype.ext (IsScalarTower.algebraMap_apply K L ℂ (x : K)).symm
  have centre : RingHom.ker ((residue V).comp (integerEmbedding V (algebraMap K ℂ))) =
      v.asIdeal := by
    rw [Ideal.map_le_iff_le_comap, RingHom.comap_ker, RingHom.comp_assoc, tower] at hV
    exact (v.isMaximal.eq_of_le (RingHom.ker_ne_top _) hV).symm
  have overBase : (z ≫ q) ≫ π = sp (integerEmbedding V (algebraMap K ℂ)) := by
    rw [Category.assoc, hq, ← Category.assoc, base, ← sp_comp, tower]
  have generic : sp V.subtype ≫ z ≫ q = P.left ≫ G.q.left ≫ q := by
    rw [← Category.assoc, gen, Category.assoc]
  rw [Ideal.map_map, tower]
  refine Wild.evaluates_of_recK π ψ v centre (z ≫ q) overBase ?_ δ hδ ?_
  · rw [generic]
    exact hunit n hn cop P hP
  · rw [generic]
    exact (hact n hn cop P hP).symm

#print axioms denseLifts_of_recK
end TorsionFields.Geometry.CMModel.GoodModel
