import Research.Geometry.Weights
import Research.Geometry.RankConjugates

/-! At a completely split prime, contraction along the embeddings labels the
primes of the smaller field without repetitions. The valuation on the
coefficient field is the exponent in the principal fractional ideal. -/
noncomputable section
namespace TorsionFields.Geometry.SplitValuations
open NumberField IsDedekindDomain HilbertRamification.Dedekind DiagonalKernel
open AlgebraicNumberTheory.PrimeSelection
open scoped Classical Pointwise nonZeroDivisors

variable {K D : Type} [Field K] [NumberField K] [Field D] [NumberField D]

/-- The integer-valued valuation on nonzero elements, positive on the maximal ideal. -/
def ord (W : Place D) (x : Dˣ) : ℤ :=
  FractionalIdeal.count D W (FractionalIdeal.spanSingleton (𝓞 D)⁰ x.val)

lemma valuation_eq (W : Place D) (x : Dˣ) : W.valuation D x.val = WithZero.exp (-ord W x) :=
  SUnitGroup.valuation_eq_exp_neg_count x W

lemma ord_eq_iff (W : Place D) (x : Dˣ) (z : ℤ) :
    ord W x = z ↔ W.valuation D x.val = WithZero.exp (-z) := by
  rw [valuation_eq, WithZero.exp_injective.eq_iff, neg_inj]

lemma ord_nonneg_iff (W : Place D) (x : Dˣ) : 0 ≤ ord W x ↔ W.valuation D x.val ≤ 1 := by
  rw [valuation_eq, ← WithZero.exp_zero, WithZero.exp_le_exp, neg_nonpos]

lemma ord_pos_iff (W : Place D) (x : Dˣ) : 0 < ord W x ↔ W.valuation D x.val < 1 := by
  rw [valuation_eq, ← WithZero.exp_zero, WithZero.exp_lt_exp, neg_lt_zero]

/-- Contraction along a specified embedding, independent of any ambient `Algebra K D`. -/
def contract (σ : K →ₐ[ℚ] D) (W : Place D) : Place K :=
  letI : Algebra K D := σ.toRingHom.toAlgebra
  finitePlaceBelow (K := K) W

lemma contract_asIdeal (σ : K →ₐ[ℚ] D) (W : Place D) :
    (contract σ W).asIdeal = W.asIdeal.comap (RingOfIntegers.mapRingHom σ.toRingHom) := rfl

lemma below_contract (σ : K →ₐ[ℚ] D) (W : Place D) :
    finitePlaceBelow (K := ℚ) (contract σ W) = finitePlaceBelow (K := ℚ) W := by
  let : Algebra K D := σ.toRingHom.toAlgebra
  exact finitePlaceBelow_finitePlaceBelow W

lemma contract_comp (σ : K →ₐ[ℚ] D) (W : Place D) (g : Gal(D/ℚ)) :
    contract (g.toAlgHom.comp σ) W = contract σ (finitePlaceEquiv ℚ D g⁻¹ W) := by
  apply HeightOneSpectrum.ext
  ext x
  rfl

lemma emb_bijective {j : Emb K → K →ₐ[ℚ] D} (hj : Function.Injective j) :
    Function.Bijective j := by
  let ι : Emb D := IsAlgClosed.lift
  have hi : Function.Injective (fun σ : K →ₐ[ℚ] D => ι.comp σ) := by
    intro σ τ h
    exact AlgHom.ext fun x => ι.injective (DFunLike.congr_fun h x)
  exact ⟨hj, fun σ => (Finite.surjective_of_injective (hi.comp hj) (ι.comp σ)).imp
    fun _ h => hi h⟩

variable [IsGalois ℚ D] {v : Place ℚ} {W : Place D}

lemma decomposition_bot (hs : FinitePlaceSplitsCompletely (L := D) v)
    (hW : finitePlaceBelow (K := ℚ) W = v) : decompositionGroup W.asIdeal Gal(D/ℚ) = ⊥ := by
  let := finitePlaceMulAction ℚ D
  have h := (finitePlaceSplitsCompletely_iff_stabilizer_eq_bot v W hW).mp hs
  refine le_antisymm (fun g hg => ?_) bot_le
  rw [← h]
  change finitePlaceEquiv ℚ D g W = W
  apply HeightOneSpectrum.ext
  rw [finitePlaceEquiv_asIdeal]
  exact hg

theorem indices_eq_one (hs : FinitePlaceSplitsCompletely (L := D) v)
    (hW : finitePlaceBelow (K := ℚ) W = v) :
    W.asIdeal.ramificationIdx (𝓞 ℚ) = 1 ∧ W.asIdeal.inertiaDeg (𝓞 ℚ) = 1 := by
  have : W.asIdeal.LiesOver v.asIdeal := ⟨congrArg HeightOneSpectrum.asIdeal hW.symm⟩
  have he := (Subgroup.eq_bot_iff_card _).mp (decomposition_bot hs hW)
  rw [dedekindRamification_decomposition_card_eq_ramificationIdxIn_mul_inertiaDegIn
      v.asIdeal v.ne_bot W.asIdeal Gal(D/ℚ),
    Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal W.asIdeal Gal(D/ℚ),
    Ideal.inertiaDegIn_eq_inertiaDeg v.asIdeal W.asIdeal Gal(D/ℚ)] at he
  exact ⟨Nat.eq_one_of_mul_eq_one_right he, Nat.eq_one_of_mul_eq_one_left he⟩

variable {p : Nat.Primes}

/-- In particular the rational prime itself is a uniformizer upstairs. -/
theorem intValuation_prime (hs : FinitePlaceSplitsCompletely (L := D) (RayClass.rationalPrime p))
    (hW : finitePlaceBelow (K := ℚ) W = RayClass.rationalPrime p) :
    W.intValuation (p.val : 𝓞 D) = WithZero.exp (-1 : ℤ) := by
  let q := RayClass.rationalPrime p
  have : W.asIdeal.LiesOver q.asIdeal := ⟨congrArg HeightOneSpectrum.asIdeal hW.symm⟩
  have he := (indices_eq_one hs hW).1
  have hm : q.asIdeal.map (algebraMap (𝓞 ℚ) (𝓞 D)) = Ideal.span {(p.val : 𝓞 D)} := by
    rw [show q.asIdeal = Ideal.span {(p.val : 𝓞 ℚ)} from rationalPrimePlace_asIdeal p,
      Ideal.map_span, Set.image_singleton, map_natCast]
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity q.asIdeal W.asIdeal
    (Ideal.map_ne_bot_of_ne_bot q.ne_bot), hm] at he
  rw [HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity _
    (Nat.cast_ne_zero.mpr p.property.ne_zero), he, Nat.cast_one]

theorem ord_prime (hs : FinitePlaceSplitsCompletely (L := D) (RayClass.rationalPrime p))
    (hW : finitePlaceBelow (K := ℚ) W = RayClass.rationalPrime p) :
    ord W (Units.mk0 (p.val : D) (Nat.cast_ne_zero.mpr p.property.ne_zero)) = 1 := by
  rw [ord_eq_iff, ← intValuation_prime hs hW, ← HeightOneSpectrum.valuation_of_algebraMap (K := D)]
  exact congrArg (W.valuation D) (map_natCast (algebraMap (𝓞 D) D) p.val).symm

/-- Two embeddings cutting out the same prime differ by an element of
its decomposition group, hence are equal at a completely split prime. -/
theorem contract_injective (hs : FinitePlaceSplitsCompletely (L := D) v)
    (hW : finitePlaceBelow (K := ℚ) W = v) :
    Function.Injective (fun σ : K →ₐ[ℚ] D => contract σ W) := by
  intro σ τ h
  let : Algebra K D := σ.toRingHom.toAlgebra
  let : IsGalois K D := IsGalois.tower_top_of_isGalois ℚ K D
  let g : Gal(D/ℚ) := AlgEquiv.ofBijective (τ.liftNormal D) (AlgHom.normal_bijective ℚ D D _)
  have hτ : τ = g.toAlgHom.comp σ := AlgHom.ext fun x => (τ.liftNormal_commutes D x).symm
  change contract σ W = contract τ W at h
  rw [hτ, contract_comp] at h
  have he : W.asIdeal.under (𝓞 K) = (g⁻¹ • W.asIdeal).under (𝓞 K) := by
    change W.asIdeal.under (𝓞 K) =
      (W.asIdeal.map (RingOfIntegers.mapAlgEquiv g⁻¹).toRingEquiv).under (𝓞 K)
    rw [← finitePlaceEquiv_asIdeal]
    exact congrArg HeightOneSpectrum.asIdeal h
  obtain ⟨ρ, hρ⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 K) (𝓞 D) Gal(D/K)
    W.asIdeal (g⁻¹ • W.asIdeal) he
  have hmem : g * ρ.restrictScalars ℚ ∈ decompositionGroup W.asIdeal Gal(D/ℚ) := by
    change (g * ρ.restrictScalars ℚ) • W.asIdeal = W.asIdeal
    rw [mul_smul]
    change g • (ρ • W.asIdeal) = W.asIdeal
    rw [← hρ, smul_inv_smul]
  rw [decomposition_bot hs hW, Subgroup.mem_bot, mul_eq_one_iff_eq_inv] at hmem
  rw [hτ, hmem]
  exact AlgHom.ext fun x => ((ρ⁻¹).commutes x).symm

/-- Every prime over the same rational prime occurs as a contraction. -/
theorem contract_surjective {j : Emb K → K →ₐ[ℚ] D} (hj : Function.Injective j)
    (hW : finitePlaceBelow (K := ℚ) W = v) {w : Place K}
    (hw : finitePlaceBelow (K := ℚ) w = v) : ∃ i, contract (j i) W = w := by
  let σ := j (IsAlgClosed.lift : Emb K)
  let : Algebra K D := σ.toRingHom.toAlgebra
  obtain ⟨Q, -, hQ, hq⟩ := Ideal.exists_ideal_over_prime_of_isIntegral w.asIdeal (⊥ : Ideal (𝓞 D))
    (by rw [Ideal.under_def, Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective _ _)];
        exact bot_le)
  have he : W.asIdeal.under (𝓞 ℚ) = Q.under (𝓞 ℚ) := by
    rw [← Ideal.under_under (B := 𝓞 K) Q, hq]
    exact congrArg HeightOneSpectrum.asIdeal (hW.trans hw.symm)
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 ℚ) (𝓞 D) Gal(D/ℚ)
    W.asIdeal Q he
  obtain ⟨i, hi⟩ := (emb_bijective hj).2 (g⁻¹.toAlgHom.comp σ)
  refine ⟨i, ?_⟩
  rw [hi, contract_comp, inv_inv]
  apply HeightOneSpectrum.ext
  change (finitePlaceEquiv ℚ D g W).asIdeal.under (𝓞 K) = w.asIdeal
  rw [finitePlaceEquiv_asIdeal]
  change (g • W.asIdeal).under (𝓞 K) = w.asIdeal
  rw [← hg, hq]

/-- The actual prime labelling used to read off the weights. -/
def contractEquiv {j : Emb K → K →ₐ[ℚ] D} (hj : Function.Injective j)
    (hs : FinitePlaceSplitsCompletely (L := D) v) (hW : finitePlaceBelow (K := ℚ) W = v) :
    Emb K ≃ Above K v :=
  Equiv.ofBijective (fun i => ⟨contract (j i) W, (below_contract _ _).trans hW⟩)
    ⟨fun _ _ h => hj (contract_injective hs hW (congrArg Subtype.val h)),
      fun w => (contract_surjective hj hW w.property).imp fun _ h => Subtype.ext h⟩

@[simp] lemma contractEquiv_apply {j : Emb K → K →ₐ[ℚ] D} (hj : Function.Injective j)
    (hs : FinitePlaceSplitsCompletely (L := D) v) (hW : finitePlaceBelow (K := ℚ) W = v)
    (i : Emb K) : (contractEquiv hj hs hW i).val = contract (j i) W := rfl

/-- Exclude finitely many places simultaneously in both fields and finitely
many rational primes. The exclusions hold for the entire fibres. -/
theorem exists_split (bad : Finset ℕ) (S : Finset (Place K)) (T : Finset (Place D)) :
    ∃ p : Nat.Primes, p.val ∉ bad ∧
      FinitePlaceSplitsCompletely (L := D) (RayClass.rationalPrime p) ∧
      Nonempty (Above D (RayClass.rationalPrime p)) ∧
      (∀ w : Place K, finitePlaceBelow (K := ℚ) w = RayClass.rationalPrime p → w ∉ S) ∧
      ∀ W : Place D, finitePlaceBelow (K := ℚ) W = RayClass.rationalPrime p → W ∉ T := by
  let U := S.image (finitePlaceBelow (K := ℚ)) ∪ T.image (finitePlaceBelow (K := ℚ))
  obtain ⟨q, hq, hs⟩ := exists_completelySplitPrime_not_mem D
    (bad ∪ U.image Rat.HeightOneSpectrum.natGenerator)
  rw [Finset.mem_union, not_or] at hq
  let u := RayClass.rationalPrime q
  have hu : u ∉ U := fun h => hq.2 ((RayClass.natGenerator_rationalPrime q) ▸
    Finset.mem_image_of_mem Rat.HeightOneSpectrum.natGenerator h)
  let w := chosenFinitePlaceExtension (L := D) u
  exact ⟨q, hq.1, hs, ⟨⟨finitePlaceExtensionCentre u w, finitePlaceBelow_finitePlaceExtensionCentre _ _⟩⟩,
    fun z hz h => hu (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨z, h, hz⟩)),
    fun z hz h => hu (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨z, h, hz⟩))⟩

#print axioms ord_prime
#print axioms contractEquiv
#print axioms exists_split
end TorsionFields.Geometry.SplitValuations
