import Research.Geometry.CMNormValuationsFiber

/-! The inverse type cuts out the integral ideal of a uniformizer idèle.
Its residue degrees, rather than the number of its prime factors, add up
to the size of the type. -/
noncomputable section
namespace TorsionFields.Geometry.CMModel
open CMReflex SplitValuations IsDedekindDomain
open scoped Classical NumberField nonZeroDivisors

variable {K D : Type} [Field K] [NumberField K] [Field D] [NumberField D]
  {B : Row K} {e : Emb D} {j : Emb K → K →ₐ[ℚ] D}
  {l : Emb (field B) → (field B) →ₐ[ℚ] D} {W : Place D} {v : Place K}
  {t : FiniteIdeleGroup K}

private lemma prime_count (ht : FiniteIdeleGroup.fractionalIdeal t = FractionalIdealGroup.prime v)
    (w : Place K) : FractionalIdeal.count K w (FiniteIdeleGroup.fractionalIdeal t).val =
      if v = w then 1 else 0 := by
  rw [ht]
  split
  · subst w
    exact FractionalIdeal.count_self K v
  · exact FractionalIdeal.count_maximal_coprime K w (by assumption)

/-- Outside the rational block of `v`, no unramifiedness is needed. -/
private lemma prime_count_off [IsGalois ℚ D]
    (hj : ∀ τ, e.comp (j τ) = τ) (hl : ∀ i, e.comp (l i) = i)
    (ht : FiniteIdeleGroup.fractionalIdeal t = FractionalIdealGroup.prime v) (w : Place (field B))
    (hw : finitePlaceBelow (K := ℚ) w ≠ finitePlaceBelow (K := ℚ) v) :
    FractionalIdeal.count (field B) w (FiniteIdeleGroup.fractionalIdeal (finiteNorm B t)).val = 0 := by
  let i := (field B).val
  let : Algebra (field B) D := (l i).toRingHom.toAlgebra
  let : IsGalois (field B) D := IsGalois.tower_top_of_isGalois ℚ (field B) D
  let V := finitePlaceExtensionCentre w (chosenFinitePlaceExtension (L := D) w)
  have hV : contract (l i) V = w := finitePlaceBelow_finitePlaceExtensionCentre _ _
  apply mul_left_cancel₀ (Int.natCast_ne_zero.mpr (overIndex_pos (l i) V).ne')
  rw [← hV, finiteNorm_count_mul hj hl, mul_zero]
  refine Finset.sum_eq_zero fun τ _ => ?_
  have hne : v ≠ contract (j τ) V := fun h => hw (by rw [← hV, h, below_contract, below_contract])
  simp only [prime_count ht, ite_eq_right hne, mul_zero, ite_self]

variable [Algebra K ℂ]

/-- Each selected prime occurs only once, even when several selected
embeddings induce it. -/
def typePrimes (B : Row K) (l : Emb (field B) → (field B) →ₐ[ℚ] D) (W : Place D) :
    Finset (Place (field B)) :=
  (typeRow B).toFinset.image fun i => contract (l i) W

def typeIdeal (B : Row K) (l : Emb (field B) → (field B) →ₐ[ℚ] D) (W : Place D) :
    Ideal (𝓞 (field B)) := ∏ w ∈ typePrimes B l W, w.asIdeal

lemma mem_typePrimes {w : Place (field B)} : w ∈ typePrimes B l W ↔
    ∃ i ∈ typeRow B, contract (l i) W = w := by
  simp only [typePrimes, Finset.mem_image, Set.mem_toFinset]

lemma typeIdeal_ne_bot (B : Row K) (l : Emb (field B) → (field B) →ₐ[ℚ] D) (W : Place D) :
    typeIdeal B l W ≠ ⊥ := Finset.prod_ne_zero_iff.mpr fun w _ => w.ne_bot

lemma count_typeIdeal (B : Row K) (l : Emb (field B) → (field B) →ₐ[ℚ] D) (W : Place D)
    (w : Place (field B)) : FractionalIdeal.count (field B) w (typeIdeal B l W) =
      if w ∈ typePrimes B l W then 1 else 0 := by
  change FractionalIdeal.count (field B) w (FractionalIdeal.coeIdealHom (𝓞 (field B))⁰ (field B)
    (∏ u ∈ typePrimes B l W, u.asIdeal)) = _
  rw [map_prod, FractionalIdeal.count_prod, ← Finset.sum_ite_eq' _ w (fun _ => (1 : ℤ))]
  case hS => exact fun u _ => FractionalIdeal.coeIdeal_ne_zero.mpr u.ne_bot
  refine Finset.sum_congr rfl fun u _ => ?_
  split
  · subst u
    exact FractionalIdeal.count_self _ _
  · exact FractionalIdeal.count_maximal_coprime _ _ (by assumption)

lemma typeIdeal_dvd_iff (x : 𝓞 (field B)) : typeIdeal B l W ∣ Ideal.span {x} ↔
    ∀ i ∈ typeRow B, NumberField.RingOfIntegers.mapRingHom (l i).toRingHom x ∈ W.asIdeal := by
  constructor
  · intro h i hi
    have hd : (contract (l i) W).asIdeal ∣ typeIdeal B l W :=
      Finset.dvd_prod_of_mem _ (mem_typePrimes.mpr ⟨i,hi,rfl⟩)
    change x ∈ (contract (l i) W).asIdeal
    exact (Ideal.span_singleton_le_iff_mem _).mp (Ideal.dvd_iff_le.mp (hd.trans h))
  · intro h
    apply Finset.prod_dvd_of_coprime
    · exact fun _ _ _ _ hne => Ideal.isCoprime_of_isMaximal
        (fun he => hne (HeightOneSpectrum.ext he))
    · intro w hw
      obtain ⟨i,hi,rfl⟩ := mem_typePrimes.mp hw
      exact Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr (h i hi))

variable [IsGalois ℚ D]

/-- The order at the prime induced by `i` is precisely the inverse-type
indicator. Only the source prime must have residue degree one. -/
theorem finiteNorm_prime_count (hj : ∀ τ, e.comp (j τ) = τ) (hl : ∀ i, e.comp (l i) = i)
    (hW : contract (j (IsScalarTower.toAlgHom ℚ K ℂ)) W = v)
    (hu : W.asIdeal.ramificationIdx (𝓞 ℚ) = 1) (hv : (Ideal.absNorm v.asIdeal).Prime)
    (ht : FiniteIdeleGroup.fractionalIdeal t = FractionalIdealGroup.prime v) (i : Emb (field B)) :
    FractionalIdeal.count (field B) (contract (l i) W)
        (FiniteIdeleGroup.fractionalIdeal (finiteNorm B t)).val =
      if i ∈ typeRow B then 1 else 0 := by
  let ι := IsScalarTower.toAlgHom ℚ K ℂ
  have hinj : Function.Injective j := Function.LeftInverse.injective (g := fun σ => e.comp σ) hj
  rw [finiteNorm_count hj hl hu, Fintype.sum_eq_single ι]
  · rw [prime_count ht, hW, ite_eq_left rfl]
    rfl
  · intro τ hτ
    have hne : v ≠ contract (j τ) W := fun he => hτ (hinj
      (contract_unique_of_prime_norm hu (σ := j ι) (hW.symm ▸ hv) (hW.trans he).symm))
    simp only [prime_count ht, ite_eq_right hne, ite_self]

/-- The inverse type is a union of whole contraction fibers. -/
theorem typeRow_iff_of_contract_eq (hj : ∀ τ, e.comp (j τ) = τ) (hl : ∀ i, e.comp (l i) = i)
    (hW : contract (j (IsScalarTower.toAlgHom ℚ K ℂ)) W = v)
    (hu : W.asIdeal.ramificationIdx (𝓞 ℚ) = 1) (hv : (Ideal.absNorm v.asIdeal).Prime)
    {i k : Emb (field B)} (h : contract (l i) W = contract (l k) W) :
    i ∈ typeRow B ↔ k ∈ typeRow B := by
  have he := finiteNorm_prime_count hj hl hW hu hv
    (t := (IdeleGroup.finitePrimeIdele v).2) (IdeleGroup.fractionalIdeal_finitePrimeIdele v)
  have hi := he i
  rw [h, he k] at hi
  split_ifs at hi <;> simp_all only [zero_ne_one, one_ne_zero]

/-- Equality in the fractional ideal group with an explicit integral ideal,
for any finite idèle of divisor `v`. -/
theorem finiteNorm_prime_ideal (hj : ∀ τ, e.comp (j τ) = τ) (hl : ∀ i, e.comp (l i) = i)
    (hW : contract (j (IsScalarTower.toAlgHom ℚ K ℂ)) W = v)
    (hu : W.asIdeal.ramificationIdx (𝓞 ℚ) = 1) (hv : (Ideal.absNorm v.asIdeal).Prime)
    (ht : FiniteIdeleGroup.fractionalIdeal t = FractionalIdealGroup.prime v) :
    (FiniteIdeleGroup.fractionalIdeal (finiteNorm B t)).val = (typeIdeal B l W :
      FractionalIdeal (𝓞 (field B))⁰ (field B)) := by
  let J : FractionalIdealGroup (field B) := Units.mk0 _
    (FractionalIdeal.coeIdeal_ne_zero.mpr (typeIdeal_ne_bot B l W))
  refine congrArg Units.val (FractionalIdealGroup.ext_count (J := J) fun w => ?_)
  change _ = FractionalIdeal.count (field B) w (typeIdeal B l W)
  rw [count_typeIdeal]
  by_cases hw : w ∈ typePrimes B l W
  · rw [ite_eq_left hw]
    obtain ⟨i,hi,rfl⟩ := mem_typePrimes.mp hw
    rw [finiteNorm_prime_count hj hl hW hu hv ht, ite_eq_left hi]
  rw [ite_eq_right hw]
  by_cases hq : finitePlaceBelow (K := ℚ) w = finitePlaceBelow (K := ℚ) v
  · have hinj : Function.Injective l := Function.LeftInverse.injective (g := fun σ => e.comp σ) hl
    rw [← hW, below_contract] at hq
    obtain ⟨i,rfl⟩ := contract_surjective hinj (W := W) rfl hq
    rw [finiteNorm_prime_count hj hl hW hu hv ht, ite_eq_right]
    exact fun hi => hw (mem_typePrimes.mpr ⟨i,hi,rfl⟩)
  exact prime_count_off hj hl ht w hq

omit [IsGalois ℚ D] in
lemma typeRow_card (hB : HalfRow B) : (typeRow B).toFinset.card = Module.finrank ℚ (field B) / 2 := by
  have hc : Function.Involutive (cc • · : Emb (field B) → Emb (field B)) :=
    fun x => by change cc • cc • x = x; rw [← mul_smul, cc_mul, one_smul]
  have h := typeRow_isHalf B hB
  have he : Set.BijOn (cc • ·) (typeRow B) (typeRow B)ᶜ := by
    refine ⟨fun x hx hm => (h x).mp hm hx, hc.injective.injOn, ?_⟩
    exact fun y hy => ⟨cc • y, (h y).mpr hy, hc y⟩
  have hn := Set.ncard_add_ncard_compl (typeRow B)
  rw [← he.ncard_eq, Nat.card_eq_fintype_card, AlgHom.card, Set.ncard_eq_toFinset_card'] at hn
  omega

/-- The absolute norm counts all embeddings, with residue degree as the
multiplicity of a possibly nonsplit target prime. -/
theorem absNorm_typeIdeal (hB : HalfRow B) (hj : ∀ τ, e.comp (j τ) = τ) (hl : ∀ i, e.comp (l i) = i)
    (hW : contract (j (IsScalarTower.toAlgHom ℚ K ℂ)) W = v)
    (hu : W.asIdeal.ramificationIdx (𝓞 ℚ) = 1) (hv : (Ideal.absNorm v.asIdeal).Prime) :
    Ideal.absNorm (typeIdeal B l W) = Ideal.absNorm v.asIdeal ^ (Module.finrank ℚ (field B) / 2) := by
  let f := fun i => contract (l i) W
  let s := (typeRow B).toFinset
  let P := typePrimes B l W
  have hq : Ideal.absNorm (finitePlaceBelow (K := ℚ) W).asIdeal = Ideal.absNorm v.asIdeal := by
    rw [← below_contract (j (IsScalarTower.toAlgHom ℚ K ℂ)), hW, (prime_absNorm_below hv).1]
  have hm : Set.MapsTo f (s : Set _) (P : Set _) := fun i hi => Finset.mem_image_of_mem f hi
  have hinj : Function.Injective l := Function.LeftInverse.injective (g := fun σ => e.comp σ) hl
  rw [typeIdeal, map_prod, ← typeRow_card hB, Finset.card_eq_sum_card_fiberwise hm,
    ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun w hw => ?_
  obtain ⟨i,hi,rfl⟩ := mem_typePrimes.mp hw
  rw [absNorm_eq_below_pow, below_contract, hq, ← card_contract_labels hinj hu i]
  congr 2
  ext k
  simp only [s, f, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset]
  exact ⟨fun h => ⟨(typeRow_iff_of_contract_eq hj hl hW hu hv h).mpr hi,h⟩, And.right⟩

#print axioms finiteNorm_prime_count
#print axioms typeRow_iff_of_contract_eq
#print axioms finiteNorm_prime_ideal
#print axioms typeIdeal_dvd_iff
#print axioms absNorm_typeIdeal
end TorsionFields.Geometry.CMModel
