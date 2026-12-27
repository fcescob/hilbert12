import Research.Geometry.KernelResidueBasic

noncomputable section
namespace TorsionFields.Geometry.KernelResidue
open IntermediateField TorsionFields.Rigidity.CM
open scoped Classical NumberField ComplexConjugate Pointwise

variable {K : Type} [Field K] [NumberField K]

private lemma act_restrict (g : Aut) (i : Emb K) :
    act K (AlgEquiv.restrictNormalHom (D K) g) i = g • i := by
  apply AlgHom.ext
  intro x
  rw [← j_apply, j_act_apply, AlgEquiv.restrictNormalHom_apply, j_apply, emb_smul_apply]

private lemma descend (f : Emb K → D K)
    (hf : ∀ (σ : Gal(D K/ℚ)) i, σ (f i) = f (act K σ i))
    (hi : ∀ i, IsIntegral ℤ (f i)) : ∃ b : 𝓞 K, ∀ i, j K i (b : K) = f i := by
  have he (g : Aut) (i : Emb K) : g (f i : ℂ) = (f (g • i) : ℂ) := by
    rw [← AlgEquiv.restrictNormalHom_apply (D K), hf, act_restrict]
  let i : Emb K := IsAlgClosed.lift
  have hm : (f i : ℂ) ∈ i.fieldRange := by
    have ha := (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (f i)).algHom (D K).val
    refine (mem_iff_fixed_complex _ ha).mpr fun g hg => ?_
    have hgi : g • i = i := AlgHom.ext fun x => hg _ ⟨x,rfl⟩
    exact (he g i).trans (congrArg (fun t => (f t : ℂ)) hgi)
  obtain ⟨b,hb⟩ := AlgHom.mem_fieldRange.mp hm
  have hb' (t : Emb K) : j K t b = f t := by
    obtain ⟨g,rfl⟩ := MulAction.exists_smul_eq Aut i t
    apply Subtype.ext
    rw [j_apply,emb_smul_apply,hb,he]
  have hint : IsIntegral ℤ b := by
    apply (isIntegral_algHom_iff ((j K i).restrictScalars ℤ) (j K i).injective).mp
    change IsIntegral ℤ (j K i b)
    rw [hb']
    exact hi i
  exact ⟨⟨b,hint⟩, hb'⟩

private lemma exists_product (w : Emb K → ℤ) (a : 𝓞 (D K)) :
    ∃ b : 𝓞 K, ∀ i, j K i (b : K) =
      ∏ σ : Gal(D K/ℚ), σ (a : D K) ^ (w (act K σ⁻¹ i)).toNat := by
  apply descend
  · intro τ i
    rw [map_prod]
    refine Fintype.prod_equiv (Equiv.mulLeft τ) _ _ fun σ => ?_
    rw [map_pow, show Equiv.mulLeft τ σ = τ * σ from rfl, AlgEquiv.mul_apply,
      mul_inv_rev, ← act_mul, inv_mul_cancel_right]
  · intro i
    exact IsIntegral.prod _ fun σ _ => (IsIntegral.map σ a.isIntegral_coe).pow _

/-- Positive part of the exponents. Using the opposite weight gives an integral
 denominator, so no inverse in a residue ring is needed for either product. -/
def product (w : Emb K → ℤ) (a : 𝓞 (D K)) : 𝓞 K := (exists_product w a).choose

theorem j_product (w : Emb K → ℤ) (a : 𝓞 (D K)) (i : Emb K) :
    j K i (product w a : K) = ∏ σ : Gal(D K/ℚ), σ (a : D K) ^ (w (act K σ⁻¹ i)).toNat :=
  (exists_product w a).choose_spec i

theorem exists_products (w : Emb K → ℤ) (a : 𝓞 (D K)) :
    ∃ b c : 𝓞 K, ∀ i,
      j K i (b : K) = (∏ σ : Gal(D K/ℚ), σ (a : D K) ^ (w (act K σ⁻¹ i)).toNat) ∧
      j K i (c : K) = (∏ σ : Gal(D K/ℚ), σ (a : D K) ^ (-w (act K σ⁻¹ i)).toNat) :=
  ⟨product w a, product (-w) a, fun i => ⟨j_product w a i,j_product (-w) a i⟩⟩

variable (w : Emb K → ℤ) {a : 𝓞 (D K)}

theorem product_ne_zero (ha : a ≠ 0) : product w a ≠ 0 := by
  let i : Emb K := IsAlgClosed.lift
  rw [← NumberField.RingOfIntegers.coe_ne_zero_iff, ← map_ne_zero (j K i), j_product]
  exact Finset.prod_ne_zero_iff.mpr fun σ _ =>
    pow_ne_zero _ ((map_ne_zero σ).mpr (NumberField.RingOfIntegers.coe_ne_zero_iff.mpr ha))

/-- Conjugate pairs contribute positive norms. Fixed factors must themselves be positive. -/
private lemma paired_product {ι : Type} [Fintype ι] (f : ι → ℂ) (e : ι → ι)
    (he : Function.Involutive e) (hf : ∀ i, f (e i) = conj (f i)) (hn : ∀ i, f i ≠ 0)
    (hp : ∀ i, e i = i → ∃ t : ℝ, 0 < t ∧ f i = t) :
    ∃ t : ℝ, 0 < t ∧ ∏ i, f i = t := by
  have h (i : ι) : (‖f i‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hn i))
  refine ⟨∏ i, ‖f i‖,Finset.prod_pos fun i _ => norm_pos_iff.mpr (hn i),?_⟩
  rw [Complex.ofReal_prod, ← div_eq_one_iff_eq (Finset.prod_ne_zero_iff.mpr fun i _ => h i),
    ← Finset.prod_div_distrib]
  refine Finset.prod_involution (fun i _ => e i) ?_ ?_ (fun _ _ => Finset.mem_univ _) (fun i _ => he i)
  · intro i _
    rw [div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero (h i) (h (e i))), hf,
      Complex.mul_conj, Complex.norm_conj, Complex.normSq_eq_norm_sq, sq, Complex.ofReal_mul]
  · intro i _ hi hfix
    obtain ⟨t,ht,ht'⟩ := hp i hfix
    apply hi
    rw [div_eq_one_iff_eq (h i),ht',Complex.norm_of_nonneg ht.le]

/-- Positivity descends even when the normal closure has no real places. -/
theorem product_pos (ha : a ≠ 0) (h : ∀ φ : D K →+* ℝ, 0 < φ (a : D K)) (ψ : K →+* ℝ) :
    0 < ψ (product w a : K) := by
  let i : Emb K := (Complex.ofRealHom.comp ψ).toRatAlgHom
  let ρ := AlgEquiv.restrictNormalHom (D K) cc
  have hi : act K ρ i = i := by
    rw [act_restrict]
    exact AlgHom.ext fun x => Complex.conj_ofReal (ψ x)
  have hρ : ρ * ρ = 1 := by rw [← map_mul,cc_mul,map_one]
  let f (σ : Gal(D K/ℚ)) := (D K).val (σ (a : D K)) ^ (w (act K σ⁻¹ i)).toNat
  have hf (σ : Gal(D K/ℚ)) : f (ρ * σ) = conj (f σ) := by
    simp only [f,AlgEquiv.mul_apply,mul_inv_rev,act_mul,inv_eq_of_mul_eq_one_left hρ,hi,map_pow]
    exact congrArg (· ^ (w (act K σ⁻¹ i)).toNat)
      (AlgEquiv.restrictNormalHom_apply (D K) cc (σ (a : D K)))
  have hn (σ : Gal(D K/ℚ)) : f σ ≠ 0 := pow_ne_zero _ ((map_ne_zero _).mpr
    ((map_ne_zero σ).mpr (NumberField.RingOfIntegers.coe_ne_zero_iff.mpr ha)))
  have hp (σ : Gal(D K/ℚ)) (hσ : ρ * σ = σ) : ∃ t : ℝ, 0 < t ∧ f σ = t := by
    let φ := ((D K).val.comp σ.toAlgHom).toRingHom
    have hr : NumberField.ComplexEmbedding.IsReal φ := by
      refine NumberField.ComplexEmbedding.isReal_iff.mpr (RingHom.ext fun x => ?_)
      exact (AlgEquiv.restrictNormalHom_apply (D K) cc (σ x)).symm.trans
        (congrArg (fun τ : Gal(D K/ℚ) => (D K).val (τ x)) hσ)
    refine ⟨hr.embedding (a : D K) ^ (w (act K σ⁻¹ i)).toNat, pow_pos (h _) _, ?_⟩
    rw [Complex.ofReal_pow,hr.coe_embedding_apply]
    rfl
  obtain ⟨t,ht,he⟩ := paired_product f (ρ * ·)
    (fun σ => by simp only [← mul_assoc,hρ,one_mul]) hf hn hp
  have he' : (ψ (product w a : K) : ℂ) = t := by
    change (D K).val (j K i (product w a : K)) = _
    rw [j_product,map_prod]
    simp only [map_pow]
    exact he
  rwa [Complex.ofReal_injective he']

/-- The descended integral numerator and denominator define a principal unit. -/
def ratio (ha : a ≠ 0) : Kˣ := Units.mk0 ((product w a : K) / (product (-w) a : K))
  (div_ne_zero (NumberField.RingOfIntegers.coe_ne_zero_iff.mpr (product_ne_zero w ha))
    (NumberField.RingOfIntegers.coe_ne_zero_iff.mpr (product_ne_zero (-w) ha)))

theorem ratio_val (ha : a ≠ 0) : (ratio w ha).val = (product w a : K) / (product (-w) a : K) := rfl

theorem j_ratio (ha : a ≠ 0) (i : Emb K) :
    j K i (ratio w ha).val = ∏ σ : Gal(D K/ℚ), σ (a : D K) ^ w (act K σ⁻¹ i) := by
  rw [ratio_val, map_div₀, j_product, j_product, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun σ _ => ?_
  have hσ := (map_ne_zero σ).mpr (NumberField.RingOfIntegers.coe_ne_zero_iff.mpr ha)
  simpa only [Int.toNat_sub_toNat_neg,zpow_natCast,Pi.neg_apply] using
    (zpow_sub₀ hσ (w (act K σ⁻¹ i)).toNat (-w (act K σ⁻¹ i)).toNat).symm

private lemma prod_zpow_sum {ι : Type} {x : ℂ} (hx : x ≠ 0) (s : Finset ι) (n : ι → ℤ) :
    ∏ k ∈ s, x ^ n k = x ^ (∑ k ∈ s, n k) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add₀ hx]

/-- Orthogonality to the rows kills every integral character in their span, without
raising the descended ratio to any additional power. -/
theorem product_kernel {w : Emb K → ℤ}
    (hw : ∀ B ∈ allRows K, ∑ i, indicator B i * w i = 0) (ha : a ≠ 0) :
    ∀ n ∈ rowLattice (allRows K), character (fun i : Emb K => Units.map i.toMonoidHom (ratio w ha)) n = 1 := by
  apply (character_span_iff _ _).mpr
  rintro _ ⟨B,hB,g,rfl⟩
  have hi (i : Emb K) : (Units.map i.toMonoidHom (ratio w ha)).val =
      ∏ σ : Gal(D K/ℚ), (D K).val (σ (a : D K)) ^ w (act K σ⁻¹ i) := by
    change (D K).val (j K i (ratio w ha).val) = _
    rw [j_ratio,map_prod]
    simp only [map_zpow₀]
  apply Units.ext
  simp only [character,Units.coe_prod,Units.val_zpow_eq_zpow_val,hi,Units.val_one,
    ← Finset.prod_zpow,← zpow_mul]
  rw [Finset.prod_comm]
  refine Finset.prod_eq_one fun σ _ => ?_
  have hn := (map_ne_zero (D K).val).mpr ((map_ne_zero σ).mpr
    (NumberField.RingOfIntegers.coe_ne_zero_iff.mpr ha))
  have he : ∑ i, w (act K σ⁻¹ i) * indicator (g • B) i = 0 := by
    refine Eq.trans ?_ (hw _ (act_preimage_allRows K σ (smul_mem_allRows hB g)))
    symm
    refine Fintype.sum_equiv (actEquiv K σ) _ _ fun i => ?_
    rw [actEquiv_apply,← act_mul,inv_mul_cancel,act_one,mul_comm]
    rfl
  rw [prod_zpow_sum hn,he,zpow_zero]

#print axioms j_product
#print axioms exists_products
#print axioms product_ne_zero
#print axioms product_pos
#print axioms ratio_val
#print axioms j_ratio
#print axioms product_kernel
end TorsionFields.Geometry.KernelResidue
