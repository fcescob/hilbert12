import Research.Geometry.CMReduction
import Research.Geometry.CMNormValuations

/-! Detect the reflex ideal directly from a Frobenius comparison on the
geometric special fibre. -/
noncomputable section
namespace TorsionFields.Geometry.CMModel
open AlgebraicGeometry CategoryTheory NumberField New New.Variety IsLocalRing Filter
open scoped Classical
set_option maxHeartbeats 1500000

/-- A comparison after projection to the model suffices: the projection
and the structure map of a fibre are jointly monic on dual-number points. -/
theorem killsTangent_of_projected_frobenius {k : Type} [Field k]
    {p h : ℕ} [Fact p.Prime] [CharP k p] {Y : Over (Spec (.of k))} [AddObj Y]
    {S X : Scheme} {q : Y.left ⟶ X} {g : X ⟶ S} {s : Spec (.of k) ⟶ S}
    (hq : IsPullback q Y.hom g s) (hh : h ≠ 0) {u : Y.left ⟶ X}
    {b : Y ⟶ Y} [IsAdditive b] (eqn : absFrobenius (l := p) h Y ≫ u = b.left ≫ q) :
    KillsTangent b := by
  intro y hy
  suffices y ≫ b = 0 ≫ b by rw [this, AddMonObj.zero_comp]
  apply Over.OverMorphism.ext
  apply hq.hom_ext
  · simpa only [Over.comp_left, Category.assoc, eqn] using
      congrArg (· ≫ u) (comp_absFrobenius_of_infinitesimal (p := p) hh hy)
  · exact (Over.w _).trans (Over.w _).symm

variable {L : Type} [Field L] [NumberField L] {η : L →+* ℂ}

lemma ker_residue_integerEmbedding_iff (V : ValuationSubring ℂ) (v : Place L) :
    RingHom.ker ((residue V).comp (integerEmbedding V η)) = v.asIdeal ↔
      ∀ x : 𝓞 L, V.valuation (η x) < 1 ↔ x ∈ v.asIdeal := by
  rw [SetLike.ext_iff]
  simp only [RingHom.mem_ker, RingHom.comp_apply, residue_eq_zero_iff, V.valuation_lt_one_iff]
  rfl

/-- A fixed finite set of places excludes only its residue characteristics,
independently of the choice of prolongation to the complex numbers. -/
theorem eventually_all_complex_valuations (η : L →+* ℂ) {P : Place L → Prop}
    (hP : ∀ᶠ v in cofinite, P v) :
    ∀ᶠ p : ℕ in cofinite, ∀ [Fact p.Prime] (V : ValuationSubring ℂ) [CharP (ResidueField V) p],
      ∃ v : Place L, P v ∧ RingHom.ker ((residue V).comp (integerEmbedding V η)) = v.asIdeal := by
  filter_upwards [((eventually_cofinite.mp hP).image
    (fun v : Place L ↦ ringChar (𝓞 L ⧸ v.asIdeal))).compl_mem_cofinite] with p hp
  intro prime V char
  let r := (residue V).comp (integerEmbedding V η)
  have mem : (p : 𝓞 L) ∈ RingHom.ker r := by
    rw [RingHom.mem_ker, map_natCast, CharP.cast_eq_zero (ResidueField V) p]
  let v : Place L := ⟨RingHom.ker r, RingHom.ker_isPrime r, fun he ↦ by
    rw [he, Ideal.mem_bot] at mem
    exact Nat.cast_ne_zero.mpr prime.out.ne_zero mem⟩
  refine ⟨v, ?_, rfl⟩
  by_contra bad
  apply hp
  have : Nontrivial (𝓞 L ⧸ v.asIdeal) := r.kerLift.domain_nontrivial
  refine ⟨v, bad, ringChar.eq_iff.mpr ((CharP.charP_iff_prime_eq_zero prime.out).mpr ?_)⟩
  rw [← map_natCast (Ideal.Quotient.mk v.asIdeal), Ideal.Quotient.eq_zero_iff_mem]
  exact mem

namespace GoodModel
variable {E : Type} [Field E] [CMType E] (G : GoodModel E L η) (V : ValuationSubring ℂ)

/-- The composite projection from the two successive pullbacks defining the
geometric fibre, over the reduction of the given embedding of the base. -/
def specialProjection :
    (Over.map (specMap ((residue V).comp (integerEmbedding V η)))).obj (G.special V) ⟶ G.A :=
  Over.homMk (Limits.pullback.fst (G.integral V).hom (specMap (residue V)) ≫
    Limits.pullback.fst G.A.hom (specMap (integerEmbedding V η))) (by
      change _ = (G.special V).hom ≫ specMap ((residue V).comp (integerEmbedding V η))
      rw [Category.assoc, Limits.pullback.condition, ← Category.assoc]
      change (_ ≫ (G.integral V).hom) ≫ _ = _
      rw [Limits.pullback.condition, Category.assoc, ModelDescent.spMap_comp_eq rfl]
      rfl)

theorem specialProjection_cartesian : IsGroupBaseChange (R := 𝓞 E) _ (G.specialProjection V) := by
  obtain ⟨q, hq, eqn⟩ := ModelDescent.compose_linear_base_changes (ModelDescent.spMap_comp_eq rfl)
    (isGroupBaseChange_counit (O := 𝓞 E) (A := G.integral V) (specMap (residue V)))
    (isGroupBaseChange_counit (O := 𝓞 E) (A := G.A) (specMap (integerEmbedding V η)))
  have he : q = G.specialProjection V := Over.OverMorphism.ext eqn
  exact he ▸ hq

/-- A scalar agreeing with Frobenius followed by any comparison on the
model reduces to zero at every selected CM embedding. The exceptional
rational primes depend only on the model, not on the comparison or scalar. -/
theorem eventually_cmType_reduction_of_frobenius :
    ∀ᶠ p : ℕ in cofinite, ∀ [Fact p.Prime] (V : ValuationSubring ℂ) [CharP (ResidueField V) p]
      (a : 𝓞 E) (f : G.A.left ⟶ G.A.left),
      absFrobenius (l := p) 1 (G.special V) ≫ (G.specialProjection V).left ≫ f =
        (a • 𝟙 (G.special V)).left ≫ (G.specialProjection V).left →
      ∀ w : InfinitePlace E, residue V (integerEmbedding V (Φ w) a) = 0 := by
  filter_upwards [eventually_all_complex_valuations η G.eventually_cmType_valuation_lt_one]
    with p good
  intro prime V char a f eqn w
  obtain ⟨v, hv, hker⟩ := good V
  have hq := G.specialProjection_cartesian V
  have kill := killsTangent_of_projected_frobenius hq.isPullback one_ne_zero eqn
  rw [residue_eq_zero_iff, V.valuation_lt_one_iff]
  exact hv V ((ker_residue_integerEmbedding_iff V v).mp hker) (residue V) hq a kill w

end GoodModel

open CMReflex

/-- For the reflex CM type, the Frobenius comparison forces the full
squarefree type ideal at the chosen prime to divide the scalar's ideal. -/
theorem eventually_typeIdeal_dvd_of_frobenius {K : Type} [Field K] [NumberField K]
    [Algebra K ℂ] {B : Row K} (hB : HalfRow B) :
    letI := CMReflex.isCMField hB
    letI := cmTypeOfHalfRow (typeRow_halfRow B hB)
    ∀ G : GoodModel (field B) L η, ∀ᶠ p : ℕ in cofinite,
      ∀ [Fact p.Prime] (V : ValuationSubring ℂ) [CharP (ResidueField V) p]
        (a : 𝓞 (field B)) (f : G.A.left ⟶ G.A.left),
      absFrobenius (l := p) 1 (G.special V) ≫ (G.specialProjection V).left ≫ f =
        (a • 𝟙 (G.special V)).left ≫ (G.specialProjection V).left →
      ∀ {D : Type} [Field D] [NumberField D] {e : Emb D}
        {l : Emb (field B) → (field B) →ₐ[ℚ] D}, (∀ i, e.comp (l i) = i) →
      ∀ {W : Place D}, RingHom.ker ((residue V).comp (integerEmbedding V e.toRingHom)) = W.asIdeal →
        typeIdeal B l W ∣ Ideal.span {a} := by
  let := CMReflex.isCMField hB
  let := cmTypeOfHalfRow (typeRow_halfRow B hB)
  intro G
  filter_upwards [G.eventually_cmType_reduction_of_frobenius] with p good
  intro prime V char a f eqn D _ _ e l hl W hW
  let φ (w : InfinitePlace (field B)) := (l (Φ w).toRatAlgHom).toRingHom
  have hφ (w) : e.toRingHom.comp (φ w) = Φ w :=
    RingHom.ext fun x ↦ DFunLike.congr_fun (hl (Φ w).toRatAlgHom) x
  apply (typeIdeal_dvd_iff_reduction hB hl _ hW φ a hφ).mpr
  intro w
  refine (congrArg (residue V) ?_).trans (good V a f eqn w)
  exact V.subtype_injective (DFunLike.congr_fun (hφ w) (a : field B))

#print axioms killsTangent_of_projected_frobenius
#print axioms eventually_all_complex_valuations
#print axioms GoodModel.specialProjection_cartesian
#print axioms GoodModel.eventually_cmType_reduction_of_frobenius
#print axioms eventually_typeIdeal_dvd_of_frobenius
end TorsionFields.Geometry.CMModel
