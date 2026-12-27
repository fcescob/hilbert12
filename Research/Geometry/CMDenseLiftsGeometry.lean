import Research.Geometry.CMFrobWord
import Research.Geometry.CMLieCompare
import Research.Geometry.WildFrobenius

/-! Lift prime-to-residue-characteristic division points and project their
reductions to the whole fibre at each chosen centre. The evaluation ideal is
the full extension of the prime downstairs, not the maximal ideal of the lift. -/
noncomputable section
namespace TorsionFields.Geometry.CMModel.GoodModel
open AlgebraicGeometry CategoryTheory NumberField New New.Variety IsLocalRing ReturnComparison
open New.WeakNeron.ProperTorsion.RationalPoint
open scoped MonoidalCategory
set_option maxHeartbeats 1000000

variable {E L : Type} [Field E] [CMType E] [Field L] [NumberField L] {η : L →+* ℂ}
  (G : GoodModel E L η) (V : ValuationSubring ℂ)

/-- The projection covers the entire topological fibre, regardless of the
transcendence degree of the residue field of the chosen valuation. -/
theorem specialProjection_range :
    Set.range (G.specialProjection V).left =
      {y | (G.A.hom y).asIdeal = RingHom.ker ((residue V).comp (integerEmbedding V η))} := by
  let r := (residue V).comp (integerEmbedding V η)
  have h := (G.specialProjection_cartesian V).isPullback
  have range : Set.range (G.specialProjection V).left =
      Set.range (Limits.pullback.fst G.A.hom (specMap r)) := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x, rfl⟩
      exact ⟨h.isoPullback.hom x, congr($h.isoPullback_hom_fst x)⟩
    · rintro _ ⟨x, rfl⟩
      exact ⟨h.isoPullback.inv x, congr($h.isoPullback_inv_fst x)⟩
  rw [range, Scheme.Pullback.range_fst]
  have centre (z : Spec (.of (ResidueField V))) : (specMap r z).asIdeal = RingHom.ker r := by
    change Ideal.comap r z.asIdeal = RingHom.ker r
    have := z.isPrime
    rw [Ideal.eq_bot_of_prime z.asIdeal, RingHom.ker_eq_comap_bot]
  ext y
  constructor
  · rintro ⟨z, hz⟩
    exact (congrArg PrimeSpectrum.asIdeal hz.symm).trans (centre z)
  · intro hy
    exact ⟨closedPoint (ResidueField V), PrimeSpectrum.ext ((centre _).trans (Eq.symm hy))⟩

/-- A special division point lifts to a marked complex point of the same
level. The closed and generic evaluations refer to one integral section. -/
theorem exists_lift_special_point {n : ℕ} (hn : (n : ResidueField V) ≠ 0)
    (y : 𝟙_ _ ⟶ G.special V) (hy : n • y = 0) :
    ∃ (x : 𝟙_ _ ⟶ G.X) (u : Spec (.of V) ⟶ G.A.left),
      n • x = 0 ∧ u ≫ G.A.hom = sp (integerEmbedding V η) ∧
      sp V.subtype ≫ u = x.left ≫ G.q.left ∧
      u (closedPoint V) = (G.specialProjection V).left (pt y) := by
  obtain ⟨π, hX, fac⟩ := G.generic_over_valuation V
  have hY := isGroupBaseChange_counit (O := 𝓞 E) (A := G.integral V) (specMap (residue V))
  have unit : IsUnit (n : V) := by rw [← residue_ne_zero_iff_isUnit, map_natCast]; exact hn
  let t : Submodule.torsionBy (𝓞 E) (𝟙_ _ ⟶ G.special V) (n : 𝓞 E) :=
    ⟨y, by rw [Submodule.mem_torsionBy_iff, Nat.cast_smul_eq_nsmul, hy]⟩
  obtain ⟨x, hx⟩ := (specializeTorsionEquiv hX hY unit).surjective t
  obtain ⟨z, ⟨-, gen, red⟩, -⟩ := specializeTorsionEquiv_section hX hY unit x
  rw [hx] at red
  let b := Limits.pullback.fst G.A.hom (specMap (integerEmbedding V η))
  let u := z.left ≫ b
  refine ⟨x.val, u, ?_, ?_, ?_, ?_⟩
  · rw [← Nat.cast_smul_eq_nsmul (𝓞 E)]
    exact x.property
  · change (z.left ≫ b) ≫ G.A.hom = _
    rw [Category.assoc, Limits.pullback.condition, ← Category.assoc]
    change (z.left ≫ (G.integral V).hom) ≫ _ = _
    rw [Over.w]
    exact Category.id_comp _
  · change specMap V.subtype ≫ z.left ≫ b = _
    rw [← Category.assoc, gen, Category.assoc, fac]
  · have eq : specMap (residue V) ≫ u = y.left ≫ (G.specialProjection V).left := by
      change specMap (residue V) ≫ z.left ≫ b = _
      rw [← Category.assoc, red, Category.assoc]
      rfl
    have : IsLocalHom (CommRingCat.ofHom (residue V)).hom := inferInstanceAs (IsLocalHom (residue V))
    rw [← Spec_closedPoint (f := CommRingCat.ofHom (residue V))]
    exact congr($eq (closedPoint (ResidueField V)))

private theorem regular_integerEmbedding : Wild.RegularScalars (integerEmbedding V η) := by
  intro a ha
  apply mul_right_injective₀
  intro e
  apply ha
  apply RingOfIntegers.ext
  apply η.injective
  exact congrArg Subtype.val (e.trans (map_zero (integerEmbedding V η)).symm)

variable {K : Type} [Field K] [NumberField K] [Algebra K L] {X : Scheme.{0}}

/-- It is enough to evaluate the image of each lifted division point. The
condition is separate for each prolongation, so ramification is unrestricted. -/
theorem denseLifts_of_evaluates (q : G.A.left ⟶ X) (ψ : X ⟶ X) (v : Place K)
    (ev : ∀ (V : ValuationSubring ℂ), v.asIdeal.map (algebraMap (𝓞 K) (𝓞 L)) ≤
        RingHom.ker ((residue V).comp (integerEmbedding V η)) →
      ∀ n : ℕ, n ≠ 0 → n.Coprime (norm v) → ∀ x : 𝟙_ _ ⟶ G.X, n • x = 0 →
      ∀ u : Spec (.of V) ⟶ G.A.left, u ≫ G.A.hom = sp (integerEmbedding V η) →
        sp V.subtype ≫ u = x.left ≫ G.q.left →
        Wild.Evaluates ψ (norm v) ((v.asIdeal.map (algebraMap (𝓞 K) (𝓞 L))).map
          (integerEmbedding V η)) (u ≫ q)) :
    Wild.DenseLifts G.A.hom q ψ v := by
  intro w hw y hy
  obtain ⟨V, hV⟩ := exists_valuation_center w η
  have range := G.specialProjection_range V
  rw [hV] at range
  obtain ⟨z, rfl⟩ := range.ge hy
  have hn : 0 < norm v := Nat.card_pos
  have dense := dense_torsion_coprime (G.special_dim V) (G.special_card V) hn.ne'
  apply map_mem_closure (G.specialProjection V).left.continuous (dense z)
  rintro _ ⟨t, ⟨n, unit, cop, ht⟩, rfl⟩
  obtain ⟨x, u, hx, base, gen, red⟩ := G.exists_lift_special_point V unit t ht
  have ne : n ≠ 0 := fun h ↦ unit (by rw [h, Nat.cast_zero])
  exact ⟨range.le ⟨pt t, rfl⟩, V, inferInstance, inferInstance, integerEmbedding V η, u,
    regular_integerEmbedding V, base, red, ev V (by rw [hV]; exact hw) n ne cop x hx u base gen⟩

#print axioms specialProjection_range
#print axioms exists_lift_special_point
#print axioms denseLifts_of_evaluates
end TorsionFields.Geometry.CMModel.GoodModel
