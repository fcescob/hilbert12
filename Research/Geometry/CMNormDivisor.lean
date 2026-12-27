import Research.Geometry.CMNormValuations
import Research.Geometry.CMNormDivisorPrincipal

/-! The finite reflex norm preserves integral divisors and rational blocks,
including at ramified primes, and is continuous for the restricted product. -/
noncomputable section
namespace TorsionFields.Geometry.CMModel
open CMReflex SplitValuations IntermediateField IsDedekindDomain Topology
open scoped Classical NumberField nonZeroDivisors

variable {K D : Type} [Field K] [NumberField K] [Field D] [NumberField D]
  {s t : FiniteIdeleGroup K}

lemma count_finiteIdele (t : FiniteIdeleGroup K) (v : Place K) :
    FractionalIdeal.count K v (FiniteIdeleGroup.fractionalIdeal t).val =
      (FiniteIdeleGroup.localOrder v (t v)).toAdd := IdeleGroup.count_fractionalIdeal (1,t) v

lemma count_finiteIdele_nonneg_iff (t : FiniteIdeleGroup K) (v : Place K) :
    0 ≤ FractionalIdeal.count K v (FiniteIdeleGroup.fractionalIdeal t).val ↔
      (t v).val ∈ v.adicCompletionIntegers K := by
  rw [count_finiteIdele, FiniteIdeleGroup.localOrder_apply, neg_nonneg,
    WithZero.log_le_iff_le_exp (Valued.v.ne_zero_iff.mpr (t v).ne_zero), WithZero.exp_zero,
    HeightOneSpectrum.mem_adicCompletionIntegers]

/-- A nonzero fractional ideal attached to a finite idèle is integral iff
every local exponent is nonnegative. -/
lemma finiteIdele_le_one_iff (t : FiniteIdeleGroup K) :
    (FiniteIdeleGroup.fractionalIdeal t).val ≤ 1 ↔
      ∀ v, 0 ≤ FractionalIdeal.count K v (FiniteIdeleGroup.fractionalIdeal t).val := by
  rw [FractionalIdeal.le_one_iff_exists_coeIdeal]
  constructor
  · rintro ⟨I,hI⟩ v
    rw [← hI]
    exact FractionalIdeal.count_coe_nonneg _ _ _
  · intro h
    let a := FiniteIdeleGroup.valuationVector t
    refine ⟨∏ v ∈ a.toAdd.support, v.asIdeal ^ (a.toAdd v).toNat, ?_⟩
    change FractionalIdeal.coeIdealHom (𝓞 K)⁰ K _ = (FractionalIdealGroup.factorization a).val
    rw [map_prod, FractionalIdealGroup.factorization_val, Finsupp.prod]
    refine Finset.prod_congr rfl fun v _ => ?_
    have hv : 0 ≤ a.toAdd v := (FractionalIdealGroup.count_factorization a v) ▸ h v
    rw [map_pow, ← zpow_natCast, Int.toNat_of_nonneg hv]
    rfl

private lemma exists_contract [IsGalois ℚ D] (σ : K →ₐ[ℚ] D) (w : Place K) :
    ∃ W, contract σ W = w := by
  let : Algebra K D := σ.toRingHom.toAlgebra
  let : IsGalois K D := IsGalois.tower_top_of_isGalois ℚ K D
  let a := chosenFinitePlaceExtension (L := D) w
  exact ⟨finitePlaceExtensionCentre w a, finitePlaceBelow_finitePlaceExtensionCentre w a⟩

private lemma atPrime_injective (σ : K →ₐ[ℚ] D) (W : Place D)
    (h : atPrime σ W s = atPrime σ W t) : s (contract σ W) = t (contract σ W) := by
  let : Algebra K D := σ.toRingHom.toAlgebra
  let f := finitePlaceAdicCompletionMap K D (contract σ W) ⟨W,rfl⟩
  exact Units.map_injective (f := f.toMonoidHom) f.injective h

local instance closureNumberField : NumberField (normalClosure ℚ K ℂ) :=
  NumberField.of_module_finite ℚ _

local instance closureGalois : IsGalois ℚ (normalClosure ℚ K ℂ) := by
  let : Normal ℚ (normalClosure ℚ K ℂ) := CMReflex.normal
  exact IsGalois.mk

private def sourceEmb (K : Type) [Field K] [NumberField K] : K →ₐ[ℚ] normalClosure ℚ K ℂ :=
  (normalClosure.algHomEquiv ℚ K ℂ).symm IsAlgClosed.lift

variable (B : Row K) {q : Place ℚ}

private def targetEmb : (field B) →ₐ[ℚ] normalClosure ℚ K ℂ :=
  normReflexEmb B (normalClosure ℚ K ℂ).val (sourceEmb K) (field B).val

/-- Componentwise order on the divisors over one rational place is preserved. -/
theorem finiteNorm_count_mono_block (h : ∀ v : Place K, finitePlaceBelow (K := ℚ) v = q →
    FractionalIdeal.count K v (FiniteIdeleGroup.fractionalIdeal s).val ≤
      FractionalIdeal.count K v (FiniteIdeleGroup.fractionalIdeal t).val)
    (w : Place (field B)) (hw : finitePlaceBelow (K := ℚ) w = q) :
    FractionalIdeal.count (field B) w (FiniteIdeleGroup.fractionalIdeal (finiteNorm B s)).val ≤
      FractionalIdeal.count (field B) w (FiniteIdeleGroup.fractionalIdeal (finiteNorm B t)).val := by
  obtain ⟨W,rfl⟩ := exists_contract (targetEmb B) w
  let e := (normalClosure ℚ K ℂ).val
  have he := finiteNorm_count_mul (normLiftEmb_spec e (sourceEmb K))
    (normReflexEmb_spec B e (sourceEmb K)) W (field B).val
  rw [below_contract] at hw
  apply le_of_mul_le_mul_left _ (Int.natCast_pos.mpr (overIndex_pos (targetEmb B) W))
  refine (he s).le.trans (le_trans ?_ (he t).symm.le)
  refine Finset.sum_le_sum fun τ _ => ?_
  split
  · exact mul_le_mul_of_nonneg_left (h _ ((below_contract _ _).trans hw)) (Int.natCast_nonneg _)
  · exact le_rfl

theorem finiteNorm_count_nonneg_block (h : ∀ v : Place K, finitePlaceBelow (K := ℚ) v = q →
    0 ≤ FractionalIdeal.count K v (FiniteIdeleGroup.fractionalIdeal t).val)
    (w : Place (field B)) (hw : finitePlaceBelow (K := ℚ) w = q) :
    0 ≤ FractionalIdeal.count (field B) w (FiniteIdeleGroup.fractionalIdeal (finiteNorm B t)).val := by
  have he := finiteNorm_count_mono_block B (s := 1) (t := t) (q := q) (fun v hv => by
    rw [map_one, Units.val_one, FractionalIdeal.count_one]; exact h v hv) w hw
  rwa [map_one, map_one, Units.val_one, FractionalIdeal.count_one] at he

/-- Integrality of the local elements, not necessarily of their inverses. -/
theorem finiteNorm_integral_block (h : ∀ v : Place K, finitePlaceBelow (K := ℚ) v = q →
    (t v).val ∈ v.adicCompletionIntegers K)
    (w : Place (field B)) (hw : finitePlaceBelow (K := ℚ) w = q) :
    (finiteNorm B t w).val ∈ w.adicCompletionIntegers (field B) := by
  simp only [← count_finiteIdele_nonneg_iff] at h ⊢
  exact finiteNorm_count_nonneg_block B h w hw

/-- Local units on a block are sent to local units on that block. -/
theorem finiteNorm_units_block (h : ∀ v : Place K, finitePlaceBelow (K := ℚ) v = q →
    t v ∈ (v.adicCompletionIntegers K).units)
    (w : Place (field B)) (hw : finitePlaceBelow (K := ℚ) w = q) :
    finiteNorm B t w ∈ (w.adicCompletionIntegers (field B)).units := by
  simp only [← FiniteIdeleGroup.localOrder_eq_zero_iff, ← count_finiteIdele] at h ⊢
  refine le_antisymm ?_ (finiteNorm_count_nonneg_block B (fun v hv => (h v hv).ge) w hw)
  have he := finiteNorm_count_mono_block B (s := t) (t := 1) (q := q) (fun v hv => by
    rw [map_one, Units.val_one, FractionalIdeal.count_one]; exact (h v hv).le) w hw
  rwa [map_one, map_one, Units.val_one, FractionalIdeal.count_one] at he

/-- The output block depends on the corresponding input block alone. -/
theorem finiteNorm_eq_block (h : ∀ v : Place K, finitePlaceBelow (K := ℚ) v = q → s v = t v)
    (w : Place (field B)) (hw : finitePlaceBelow (K := ℚ) w = q) :
    finiteNorm B s w = finiteNorm B t w := by
  obtain ⟨W,rfl⟩ := exists_contract (targetEmb B) w
  let e := (normalClosure ℚ K ℂ).val
  have he := finiteNorm_atPrime (normLiftEmb_spec e (sourceEmb K))
    (normReflexEmb_spec B e (sourceEmb K)) W (field B).val
  rw [below_contract] at hw
  apply atPrime_injective
  refine (he s).trans (Eq.trans ?_ (he t).symm)
  refine Finset.prod_congr rfl fun τ _ => ?_
  split
  · unfold atPrime
    rw [h _ ((below_contract _ _).trans hw)]
  · rfl

theorem finiteNorm_one_block (h : ∀ v : Place K, finitePlaceBelow (K := ℚ) v = q → t v = 1)
    (w : Place (field B)) (hw : finitePlaceBelow (K := ℚ) w = q) : finiteNorm B t w = 1 := by
  rw [finiteNorm_eq_block B (t := 1) h w hw, map_one]
  rfl

theorem finiteNorm_mem_integralSubgroup (h : t ∈ FiniteIdeleGroup.integralSubgroup) :
    finiteNorm B t ∈ FiniteIdeleGroup.integralSubgroup :=
  fun w => finiteNorm_units_block B (fun v _ => h v) w rfl

/-- Integral divisors are preserved at all finite places. -/
theorem finiteNorm_le_one (h : (FiniteIdeleGroup.fractionalIdeal t).val ≤ 1) :
    (FiniteIdeleGroup.fractionalIdeal (finiteNorm B t)).val ≤ 1 := by
  rw [finiteIdele_le_one_iff] at h ⊢
  exact fun w => finiteNorm_count_nonneg_block B (fun v _ => h v) w rfl

theorem finiteNorm_integral_divisor {I : Ideal (𝓞 K)}
    (h : (FiniteIdeleGroup.fractionalIdeal t).val = I) :
    ∃ J : Ideal (𝓞 (field B)), (FiniteIdeleGroup.fractionalIdeal (finiteNorm B t)).val = J := by
  obtain ⟨J,hJ⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp
    (finiteNorm_le_one B (t := t) (FractionalIdeal.le_one_iff_exists_coeIdeal.mpr ⟨I,h.symm⟩))
  exact ⟨J,hJ.symm⟩

private lemma continuous_atPrime_val (σ : K →ₐ[ℚ] D) (W : Place D) :
    Continuous (fun t => (atPrime σ W t).val) := by
  let : Algebra K D := σ.toRingHom.toAlgebra
  have he : Continuous (fun t : FiniteIdeleGroup K => t (contract σ W)) :=
    RestrictedProduct.continuous_eval _
  exact (finitePlaceAdicCompletionMap_continuous K D (contract σ W) ⟨W,rfl⟩).comp
    (Units.continuous_val.comp he)

/-- On the compact integral unit subgroup of the target the entire topology
is detected by evaluation at primes of the common field. -/
private lemma inducing_atPrime [IsGalois ℚ D] (σ : K →ₐ[ℚ] D) :
    IsInducing (fun t : FiniteIdeleGroup.integralSubgroup (K := K) =>
      fun W => (atPrime σ W t.val).val) := by
  have : CompactSpace (FiniteIdeleGroup.integralSubgroup (K := K)) :=
    isCompact_iff_compactSpace.mp FiniteIdeleGroup.isCompact_integralSubgroup
  apply IsClosedEmbedding.isInducing
  apply Continuous.isClosedEmbedding
  · exact continuous_pi fun W => (continuous_atPrime_val σ W).comp continuous_subtype_val
  · intro x y he
    apply Subtype.ext
    apply RestrictedProduct.ext
    intro w
    obtain ⟨W,rfl⟩ := exists_contract σ w
    exact atPrime_injective σ W (Units.ext (congrFun he W))

/-- Relative to the open source unit subgroup the map lands in the compact
target unit subgroup. Its coordinates are finite products of continuous maps. -/
theorem continuousAt_one_finiteNorm : ContinuousAt (finiteNorm B) 1 := by
  let U := FiniteIdeleGroup.integralSubgroup (K := K)
  let V := FiniteIdeleGroup.integralSubgroup (K := field B)
  let f : U → V := fun t => ⟨finiteNorm B t.val, finiteNorm_mem_integralSubgroup B t.property⟩
  have hU : IsOpen (U : Set (FiniteIdeleGroup K)) :=
    RestrictedProduct.isOpen_forall_mem (isOpen_finiteLocalUnits K)
  have hf : Continuous f := by
    rw [(inducing_atPrime (targetEmb B)).continuous_iff]
    refine continuous_pi fun W => ?_
    let e := (normalClosure ℚ K ℂ).val
    have he := finiteNorm_atPrime (normLiftEmb_spec e (sourceEmb K))
      (normReflexEmb_spec B e (sourceEmb K)) W (field B).val
    change Continuous (fun t : U => (atPrime (normReflexEmb B e (sourceEmb K) (field B).val) W
      (finiteNorm B t.val)).val)
    simp only [he, Units.coe_prod]
    apply continuous_finsetProd
    intro τ _
    by_cases h : τ ∈ (embEquiv B (field B).val).val
    · simp only [h, ite_true]
      exact (continuous_atPrime_val _ W).comp continuous_subtype_val
    · simp only [h, ite_false]
      exact continuous_const
  exact (hU.isOpenEmbedding_subtypeVal.continuousAt_iff (g := finiteNorm B) (x := (1 : U))).mp
    (continuous_subtype_val.comp hf).continuousAt

theorem continuous_finiteNorm : Continuous (finiteNorm B) :=
  continuous_of_continuousAt_one _ (continuousAt_one_finiteNorm B)

#print axioms finiteNorm_count_mono_block
#print axioms finiteNorm_integral_block
#print axioms finiteNorm_units_block
#print axioms finiteNorm_one_block
#print axioms finiteNorm_integral_divisor
#print axioms continuousAt_one_finiteNorm
#print axioms continuous_finiteNorm
end TorsionFields.Geometry.CMModel
