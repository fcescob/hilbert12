import Research.Geometry.MissingDirectionWeights
import Research.Geometry.MissingProjection
import Research.Geometry.MissingResidue
import Research.Geometry.SplitComponents

/-! A split block supports an integral idèle on which every row vanishes,
but which a continuous character of prime order detects. -/
noncomputable section
namespace TorsionFields.Geometry.Missing
open IntermediateField TorsionFields.Rigidity.CM SplitComponents
open IsDedekindDomain.HeightOneSpectrum
open scoped Classical NumberField Pointwise TensorProduct

variable {K : Type} [Field K] [NumberField K] {v : Place ℚ}

private lemma character_of_orthogonal {G : Type} [CommGroup G] (y : G) {w : Emb K → ℤ}
    (hw : ∀ B ∈ allRows K, ∑ i, indicator B i * w i = 0) {B : Row K} (hB : B ∈ allRows K)
    (g : Aut) : character (fun i => y ^ w i) (fun i => indicator B (g • i)) = 1 := by
  have he : ∑ i, indicator B (g • i) * w i = 0 := by
    simpa only [indicator, Set.mem_inv_smul_set_iff] using hw _ (smul_mem_allRows hB g⁻¹)
  have hp (s : Finset (Emb K)) :
      ∏ i ∈ s, (y ^ w i) ^ indicator B (g • i) = y ^ (∑ i ∈ s, indicator B (g • i) * w i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add, zpow_mul']
  rw [character, hp, he, zpow_zero]

/-- Finite-order tuples give actual units at every completion above the block. -/
private lemma integral_of_torsion_components {u : IdeleGroup K} {n : ℕ} (hn : 0 < n)
    (hu : ∀ p : Place ℚ, component K p u ^ n = 1) : u ∈ U K := by
  apply (FiniteIdeleGroup.mem_integralSubgroup_iff u.2).mpr
  intro w
  let p := finitePlaceBelow (K := ℚ) w
  have h : (u.2 w) ^ n = 1 := (component_eq_one_iff_above p (u := u ^ n)).mp
    (by rw [map_pow, hu]) ⟨w, rfl⟩
  rw [adicCompletionIntegers.mem_units_iff_valued_eq_one,
    ← pow_eq_one_iff_of_nonneg zero_le hn.ne', ← map_pow, ← Units.val_pow_eq_pow_val, h,
    Units.val_one, map_one]

/-- Prescribe the whole tuple, not just one coordinate of the local splitting.
Orthogonality applies to every conjugate of each row. -/
theorem exists_block_of_orthogonal {D : IntermediateField ℚ ℂ} [FiniteDimensional ℚ D]
    [Normal ℚ D] (j : D →ₐ[ℚ] v.adicCompletion ℚ) (s : Emb K → K →ₐ[ℚ] D)
    (hs : ∀ i, D.val.comp (s i) = i) {w : Emb K → ℤ}
    (hw : ∀ B ∈ allRows K, ∑ i, indicator B i * w i = 0)
    {y : (v.adicCompletion ℚ)ˣ} (hy : IsOfFinOrder y) :
    ∃ u ∈ blockKernel (allRows K) v,
      ∀ i, evalUnit (j.comp (s i)) (component K v u) = y ^ w i := by
  let f (i : Emb K) := j.comp (s i)
  have hf : Function.Injective f := by
    intro i k h
    have he : s i = s k := AlgHom.ext fun x => j.injective (DFunLike.congr_fun h x)
    rw [← hs i, he, hs]
  have hbij := evalUnit_bijective f hf (AlgHom.card ℚ K ℂ)
  obtain ⟨x,hx⟩ := hbij.surjective (fun i => y ^ w i)
  obtain ⟨n,hn,hyn⟩ := isOfFinOrder_iff_pow_eq_one.mp hy
  have hxn : x ^ n = 1 := by
    apply hbij.injective
    funext i
    change evalUnit (f i) (x ^ n) = evalUnit (f i) 1
    have hi : evalUnit (f i) x = y ^ w i := congrFun hx i
    rw [map_pow, map_one, hi, ← zpow_natCast, ← zpow_mul, zpow_mul', zpow_natCast, hyn, one_zpow]
  obtain ⟨a,ha,ha'⟩ := exists_single_component v x
  let u : IdeleGroup K := (1, a.2)
  have hv : component K v u = x := (component_eq_of_finite_eq v (u := u) (t := a) rfl).trans ha
  have hoff (p : Place ℚ) (hp : p ≠ v) : component K p u = 1 :=
    (component_eq_of_finite_eq p (u := u) (t := a) rfl).trans (ha' p hp)
  refine ⟨u, ⟨⟨integral_of_torsion_components hn ?_, ?_⟩, rfl, hoff⟩, ?_⟩
  · intro p
    by_cases h : p = v
    · rw [h, hv, hxn]
    · rw [hoff p h, one_pow]
  · intro B hB p
    by_cases h : p = v
    · subst p
      change character (fun i => atEmbedding v i (component K v u)) (indicator B) = 1
      rw [hv]
      exact (tensor_character_iff j (MonoidHom.id _) Function.injective_id s hs
        (fun i => y ^ w i) x (congrFun hx) (indicator B)).mpr (character_of_orthogonal y hw hB)
    · simp [weightNorm, hoff p h, character]
  · rw [hv]
    exact congrFun hx

/-- A nonzero coordinate modulo `t` makes the character surjective on the
integral kernel of all rows in the selected block. -/
theorem infinite_directions (K : Type) [Field K] [NumberField K] [Infinite (𝓞 K)ˣ]
    {t : ℕ} [Fact t.Prime] : {v : Place ℚ | Direction K t v}.Infinite := by
  obtain ⟨w,hw,i,hi⟩ := exists_direction_weights K t
  let D := normalClosure ℚ K ℂ
  let : IsNormalClosure ℚ K D := Algebra.IsAlgebraic.isNormalClosure_normalClosure
    fun _ => IsAlgClosed.splits _
  let : Normal ℚ D := IsNormalClosure.normal (K := K)
  let s := (normalClosure.algHomEquiv ℚ K ℂ).symm
  have hs (k : Emb K) : D.val.comp (s k) = k := s.symm_apply_apply k
  refine (infinite_places_with_cyclic_embedding D t).mono ?_
  rintro v ⟨⟨j⟩,c,hc⟩
  obtain ⟨χ,y,hopen,hy,hχ⟩ := exists_character_torsion v c hc
  obtain ⟨u,hu,he⟩ := exists_block_of_orthogonal j s hs hw hy
  let f := (evalUnit (j.comp (s i))).comp (component K v)
  refine ⟨χ.comp f, hopen.preimage (continuous_eval_component (j.comp (s i))), ?_, ?_⟩
  · intro a ha
    simp only [f, MonoidHom.comp_apply, ha, map_one]
  · intro z
    have hne : (χ y).toAdd ≠ 0 := hχ
    obtain ⟨k,hk⟩ := ZMod.intCast_surjective (z.toAdd / ((w i : ZMod t) * (χ y).toAdd))
    refine ⟨u ^ k, Subgroup.zpow_mem _ hu k, ?_⟩
    rw [map_zpow, MonoidHom.comp_apply, show f u = y ^ w i from he i, map_zpow]
    change k • (w i • (χ y).toAdd) = z.toAdd
    rw [zsmul_eq_mul, zsmul_eq_mul, hk, div_mul_cancel₀ _ (mul_ne_zero hi hne)]

#print axioms exists_block_of_orthogonal
#print axioms infinite_directions
end TorsionFields.Geometry.Missing
