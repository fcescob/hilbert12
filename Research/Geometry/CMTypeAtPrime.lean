import Research.Geometry.CMLieCompare

/-! The reflex norm ideal at degree-one primes and its divisibility into
any scalar supplied by a geometric Frobenius comparison. -/
noncomputable section
namespace TorsionFields.Geometry.CMModel
open AlgebraicGeometry CategoryTheory NumberField New New.Variety IsLocalRing Filter
open IntermediateField CMReflex SplitValuations
open scoped Classical nonZeroDivisors
set_option maxHeartbeats 1500000

/-- A cofinite condition on natural numbers holds at the norms of all but
finitely many finite places. -/
theorem eventually_place_norm (K : Type) [Field K] [NumberField K] {P : ℕ → Prop}
    (h : ∀ᶠ n in cofinite, P n) : ∀ᶠ v : Place K in cofinite, P (norm v) := by
  obtain ⟨b, hb⟩ := (eventually_cofinite.mp h).bddAbove
  apply eventually_cofinite.mpr
  exact (Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le (S := 𝓞 K) b).subset
    fun v hv ↦ hb (show ¬ P (norm v) from hv)

/-- Only the prime divisors of the different can cause multiplicities in
the contraction count. -/
theorem eventually_unramified_indices (D : Type) [Field D] [NumberField D] :
    ∀ᶠ W : Place D in cofinite, W.asIdeal.ramificationIdx (𝓞 ℚ) = 1 := by
  have hd : differentIdeal (𝓞 ℚ) (𝓞 D) ≠ 0 := differentIdeal_ne_bot
  filter_upwards [(Ideal.finite_factors hd).compl_mem_cofinite] with W hW
  have : Algebra.IsUnramifiedAt (𝓞 ℚ) W.asIdeal := not_dvd_differentIdeal_iff.mp hW
  exact W.asIdeal.ramificationIdx_eq_one _

variable {K L : Type} [Field K] [NumberField K] [Algebra K ℂ] [Field L] [NumberField L]
    {η : L →+* ℂ} {B : Row K}

/-- The two centres of a single valuation contract along the embedding
that respects the chosen copies of the fields in the complex numbers. -/
theorem contract_of_residue_kernel {D : Type} [Field D] [NumberField D]
    {e : Emb D} {σ : K →ₐ[ℚ] D} {V : ValuationSubring ℂ} {W : Place D} {v : Place K}
    (hσ : e.comp σ = IsScalarTower.toAlgHom ℚ K ℂ)
    (hW : RingHom.ker ((residue V).comp (integerEmbedding V e.toRingHom)) = W.asIdeal)
    (hv : RingHom.ker ((residue V).comp (integerEmbedding V (algebraMap K ℂ))) = v.asIdeal) :
    contract σ W = v := by
  apply IsDedekindDomain.HeightOneSpectrum.ext
  rw [contract_asIdeal, ← hW, ← hv]
  ext x
  have he : integerEmbedding V e.toRingHom (RingOfIntegers.mapRingHom σ.toRingHom x) =
      integerEmbedding V (algebraMap K ℂ) x :=
    V.subtype_injective (DFunLike.congr_fun hσ (x : K))
  simp only [Ideal.mem_comap, RingHom.mem_ker, RingHom.comp_apply, he]

/-- For almost every degree-one prime of the source field, the integral
ideal of the reflex norm of a uniformizer has the prescribed norm and
divides every scalar whose projection agrees with Frobenius followed by
a comparison on the model. The same exceptional set works for all
prolongations, scalars and comparisons. -/
theorem eventually_typeIdeal_at_prime (hB : HalfRow B) :
    letI := CMReflex.isCMField hB
    letI := cmTypeOfHalfRow (typeRow_halfRow B hB)
    ∀ G : GoodModel (field B) L η, ∀ᶠ v : Place K in cofinite,
      ∀ [Fact (norm v).Prime] (V : ValuationSubring ℂ) [CharP (ResidueField V) (norm v)],
      RingHom.ker ((residue V).comp (integerEmbedding V (algebraMap K ℂ))) = v.asIdeal →
      ∃ J : Ideal (𝓞 (field B)),
        (FiniteIdeleGroup.fractionalIdeal (finiteNorm B (IdeleGroup.finitePrimeIdele v).2)).val =
          (J : FractionalIdeal (𝓞 (field B))⁰ (field B)) ∧
        Ideal.absNorm J = norm v ^ (Module.finrank ℚ (field B) / 2) ∧
        ∀ (a : 𝓞 (field B)) (f : G.A.left ⟶ G.A.left),
          absFrobenius (l := norm v) 1 (G.special V) ≫ (G.specialProjection V).left ≫ f =
            (a • 𝟙 (G.special V)).left ≫ (G.specialProjection V).left →
          J ∣ Ideal.span {a} := by
  let := CMReflex.isCMField hB
  let := cmTypeOfHalfRow (typeRow_halfRow B hB)
  intro G
  let D := normalClosure ℚ K ℂ
  let : NumberField D := NumberField.of_module_finite ℚ _
  have : Normal ℚ D := CMReflex.normal
  have : IsGalois ℚ D := IsGalois.mk
  let e : Emb D := (normalClosure ℚ K ℂ).val
  obtain ⟨σ, hσ⟩ := (normalClosure.algHomEquiv ℚ K ℂ).surjective (IsScalarTower.toAlgHom ℚ K ℂ)
  change e.comp σ = IsScalarTower.toAlgHom ℚ K ℂ at hσ
  filter_upwards [eventually_place_norm K (eventually_typeIdeal_dvd_of_frobenius hB G),
    eventually_place_norm K (eventually_all_complex_valuations e.toRingHom
      (eventually_unramified_indices D))] with v lie unram
  intro prime V char hv
  obtain ⟨W, hu, hW⟩ := unram V
  have hc := contract_of_residue_kernel hσ hW hv
  obtain ⟨hJ, hn, -⟩ := finiteNorm_uniformizer hB hσ hc hu prime.out
  refine ⟨typeIdeal B (normReflexEmb B e σ) W, hJ, hn, fun a f eqn ↦ ?_⟩
  exact lie V a f eqn (normReflexEmb_spec B e σ) hW

#print axioms eventually_place_norm
#print axioms eventually_unramified_indices
#print axioms contract_of_residue_kernel
#print axioms eventually_typeIdeal_at_prime
end TorsionFields.Geometry.CMModel
