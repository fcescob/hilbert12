import Research.Geometry.CMReflexDiagonal
import Research.Geometry.SplitValuations

/-! Read the reflex norm at one prime of a common field, including the
ramification factors on both sides. -/
noncomputable section
namespace TorsionFields.Geometry.CMModel
open CMReflex SplitValuations DiagonalKernel TorsionFields.Rigidity.CM
open scoped Classical TensorProduct NumberField

variable {K D : Type} [Field K] [NumberField K] [Field D] [NumberField D]

/-- The ramification index relative to a specified coefficient embedding. -/
def overIndex (σ : K →ₐ[ℚ] D) (W : Place D) : ℕ :=
  letI : Algebra K D := σ.toRingHom.toAlgebra
  W.asIdeal.ramificationIdx (𝓞 K)

lemma overIndex_pos (σ : K →ₐ[ℚ] D) (W : Place D) : 0 < overIndex σ W := by
  let : Algebra K D := σ.toRingHom.toAlgebra
  exact Ideal.ramificationIdx_pos _ _

lemma overIndex_eq_one (σ : K →ₐ[ℚ] D) {W : Place D}
    (hu : W.asIdeal.ramificationIdx (𝓞 ℚ) = 1) : overIndex σ W = 1 := by
  let : Algebra K D := σ.toRingHom.toAlgebra
  have : W.asIdeal.LiesOver (contract σ W).asIdeal := ⟨rfl⟩
  exact Nat.eq_one_of_dvd_one (hu ▸
    Ideal.ramificationIdx_above_dvd (R := 𝓞 ℚ) (contract σ W).asIdeal W.asIdeal)

/-- Evaluate a finite idèle in the completion at `W`, via `σ`. -/
def atPrime (σ : K →ₐ[ℚ] D) (W : Place D) (t : FiniteIdeleGroup K) : (W.adicCompletion D)ˣ :=
  letI : Algebra K D := σ.toRingHom.toAlgebra
  Units.map (finitePlaceAdicCompletionMap K D (contract σ W) ⟨W,rfl⟩).toMonoidHom
    (t (contract σ W))

lemma localOrder_atPrime (σ : K →ₐ[ℚ] D) (W : Place D) (t : FiniteIdeleGroup K) :
    (FiniteIdeleGroup.localOrder W (atPrime σ W t)).toAdd =
      (overIndex σ W : ℤ) * FractionalIdeal.count K (contract σ W)
        (FiniteIdeleGroup.fractionalIdeal t).val := by
  let : Algebra K D := σ.toRingHom.toAlgebra
  let w := contract σ W
  have : W.asIdeal.LiesOver w.asIdeal := ⟨rfl⟩
  have h := localOrder_finitePlaceAdicCompletionMap K D w ⟨W, rfl⟩ (t w)
  dsimp only at h
  rw [Ideal.ramificationIdx'_eq_ramificationIdx _ _ w.ne_bot] at h
  exact h.trans (congrArg ((overIndex σ W : ℤ) * ·)
    (IdeleGroup.count_fractionalIdeal (1,t) w).symm)

private lemma atPrime_eq (σ : K →ₐ[ℚ] D) {q : Place ℚ} (W : Above D q) (t : IdeleGroup K) :
    (atPrime σ W.val t.2).val = projection q W
      (mapTensor (q.adicCompletion ℚ) σ (component K q t).val) := by
  let : Algebra K D := σ.toRingHom.toAlgebra
  let w : Above K q := ⟨contract σ W.val, (below_contract _ _).trans W.property⟩
  let f := finitePlaceAdicCompletionMap K D w.val ⟨W.val, rfl⟩
  change f (t.2 w.val).val = _
  rw [← component_block q t w]
  change f (projection q w (component K q t).val) = _
  induction (component K q t).val using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | tmul a k =>
    rw [projection_tmul, map_mul, mapTensor, Algebra.TensorProduct.map_tmul, projection_tmul,
      AlgHom.id_apply, finitePlaceAdicCompletionMap_comp ℚ D q w.val W.val w.property rfl W.property]
    exact congrArg (_ * ·) (finitePlaceAdicCompletionMap_coe K D w.val ⟨W.val,rfl⟩ k)

variable {B : Row K} {e : Emb D} {j : Emb K → K →ₐ[ℚ] D}
  {l : Emb (field B) → (field B) →ₐ[ℚ] D}

/-- The selected product holds in the actual completion of `D`. -/
theorem finiteNorm_atPrime (hj : ∀ τ, e.comp (j τ) = τ) (hl : ∀ i, e.comp (l i) = i)
    (W : Place D) (i : Emb (field B)) (t : FiniteIdeleGroup K) :
    atPrime (l i) W (finiteNorm B t) =
      ∏ τ : Emb K, if τ ∈ (embEquiv B i).val then atPrime (j τ) W t else 1 := by
  let q := finitePlaceBelow (K := ℚ) W
  let U : Above D q := ⟨W,rfl⟩
  let A := q.adicCompletion ℚ
  let a : IdeleGroup K := (1,t)
  have he : mapTensor A (l i) (component (field B) q (ideleNorm B a)).val =
      rowProduct A (embEquiv B i).val j (component K q a).val := by
    apply mapTensor_injective A e
    rw [mapTensor_comp, hl]
    refine (congrArg Units.val (ideleNorm_at B i q a)).trans ?_
    simp only [rowProduct, weightNorm, MonoidHom.coe_mk, OneHom.coe_mk, character,
      Units.coe_prod, map_prod]
    refine Finset.prod_congr rfl fun τ _ => ?_
    by_cases h : τ ∈ (embEquiv B i).val
    · simp only [indicator, h, ite_true, zpow_one, mapTensor_comp, hj]
      rfl
    · simp [indicator,h]
  apply Units.ext
  change (atPrime (l i) U.val (ideleNorm B a).2).val = _
  rw [atPrime_eq, he, Units.coe_prod]
  simp only [rowProduct, MonoidHom.coe_mk, OneHom.coe_mk, map_prod]
  refine Finset.prod_congr rfl fun τ _ => ?_
  by_cases h : τ ∈ (embEquiv B i).val
  · simp only [h, ite_true]
    exact (atPrime_eq (j τ) U a).symm
  · simp [h]

/-- Valuation formula for any input, including at ramified primes. -/
theorem finiteNorm_count_mul (hj : ∀ τ, e.comp (j τ) = τ) (hl : ∀ i, e.comp (l i) = i)
    (W : Place D) (i : Emb (field B)) (t : FiniteIdeleGroup K) :
    (overIndex (l i) W : ℤ) * FractionalIdeal.count (field B) (contract (l i) W)
        (FiniteIdeleGroup.fractionalIdeal (finiteNorm B t)).val =
      ∑ τ : Emb K, if τ ∈ (embEquiv B i).val then (overIndex (j τ) W : ℤ) *
        FractionalIdeal.count K (contract (j τ) W) (FiniteIdeleGroup.fractionalIdeal t).val else 0 := by
  rw [← localOrder_atPrime, finiteNorm_atPrime hj hl, map_prod, toAdd_prod]
  refine Finset.sum_congr rfl fun τ _ => ?_
  by_cases h : τ ∈ (embEquiv B i).val
  · simp only [h, ite_true, localOrder_atPrime]
  · simp [h]

theorem finiteNorm_count (hj : ∀ τ, e.comp (j τ) = τ) (hl : ∀ i, e.comp (l i) = i)
    {W : Place D} (hu : W.asIdeal.ramificationIdx (𝓞 ℚ) = 1)
    (i : Emb (field B)) (t : FiniteIdeleGroup K) :
    FractionalIdeal.count (field B) (contract (l i) W)
        (FiniteIdeleGroup.fractionalIdeal (finiteNorm B t)).val =
      ∑ τ : Emb K, if τ ∈ (embEquiv B i).val then
        FractionalIdeal.count K (contract (j τ) W) (FiniteIdeleGroup.fractionalIdeal t).val else 0 := by
  simpa only [overIndex_eq_one _ hu, Nat.cast_one, one_mul] using finiteNorm_count_mul hj hl W i t

#print axioms finiteNorm_atPrime
#print axioms finiteNorm_count_mul
#print axioms finiteNorm_count
end TorsionFields.Geometry.CMModel
