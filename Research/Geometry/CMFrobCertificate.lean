import Research.Geometry.CMTypeAtPrime
import Research.Geometry.CMCompareEstimate
import Research.Geometry.CMActsFrob
import Research.Geometry.CMCertificateBound

/-! A comparison certificate at every prolongation of almost every degree-one
prime. Its scalar acts on all levels prime to the residue characteristic. -/
noncomputable section
namespace TorsionFields.Geometry.CMModel
open NumberField New IsLocalRing Filter CMReflex
open scoped Classical nonZeroDivisors
set_option maxHeartbeats 1500000

/-- The sharp ideal norm forces both the ideal identity and equality of
the archimedean absolute values of the normalized return scalar. -/
private theorem certificate_of_frob_estimate {E : Type} [Field E] [CMType E]
    {p h : ℕ} {a b d : 𝓞 E} {J : Ideal (𝓞 E)} {x : FiniteIdeleGroup E}
    (hp : p.Prime) (ha : a ≠ 0) (hd : d ≠ 0) (he : a ^ h = b * d)
    (hJ : (FiniteIdeleGroup.fractionalIdeal x).val = (J : FractionalIdeal (𝓞 E)⁰ E))
    (hn : Ideal.absNorm J = p ^ (Module.finrank ℚ E / 2)) (dvd : J ∣ Ideal.span {a})
    (harch : ∀ τ : Emb E, ‖τ (d : E)‖ ≤ (Real.sqrt p) ^ h)
    (hlt : Ideal.absNorm (Ideal.span {b}) < p) : Certificate h b x (toUnit a ha) := by
  have deg : Module.finrank ℚ E = 2 * (Module.finrank ℚ E / 2) := by
    apply (Nat.mul_div_cancel' _).symm
    rw [← InfinitePlace.card_add_two_mul_card_eq_rank, IsTotallyComplex.nrRealPlaces_eq_zero,
      zero_add]
    exact dvd_mul_right _ _
  have span := frob_span_eq_pow hp deg hn ha he dvd harch hlt
  have norm_eq : Ideal.absNorm (Ideal.span {d}) = (p ^ (Module.finrank ℚ E / 2)) ^ h := by
    rw [span, map_pow, hn]
  refine ⟨toUnit d hd, ?_, ?_, balanced_of_frob_bound hd deg norm_eq harch⟩
  · simpa only [map_pow, map_mul, toUnit_val] using congrArg (algebraMap (𝓞 E) E) he
  · apply Units.ext
    rw [coe_toPrincipalIdeal, Units.val_pow_eq_pow_val, hJ, ← FractionalIdeal.coeIdeal_pow,
      ← span, FractionalIdeal.coeIdeal_span_singleton]
    rfl

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    {T : IntermediateField K ℂ} [NumberField T] [IsGalois K T] {B : Row K}

/-- The residue characteristic is determined by the centre when the
absolute norm of that centre is prime. -/
lemma charP_of_prime_norm_center {v : Place K} [prime : Fact (norm v).Prime]
    {V : ValuationSubring ℂ}
    (hv : RingHom.ker ((residue V).comp (integerEmbedding V (algebraMap K ℂ))) = v.asIdeal) :
    CharP (ResidueField V) (norm v) := by
  apply (CharP.charP_iff_prime_eq_zero prime.out).mpr
  rw [← map_natCast ((residue V).comp (integerEmbedding V (algebraMap K ℂ))),
    ← RingHom.mem_ker, hv]
  exact Ideal.absNorm_mem v.asIdeal

/-- Every arithmetic Frobenius at a good degree-one prime supplies a
one-letter word for the reflex norm. The excluded places are independent
of the valuation, the lift of Frobenius and the division level. -/
theorem eventually_word_of_absoluteFrobAt (hB : HalfRow B) :
    letI := CMReflex.isCMField hB
    letI := cmTypeOfHalfRow (typeRow_halfRow B hB)
    ∀ (G : GoodModel (field B) T T.val.toRingHom) (C : Comparisons K G), G.HasGenericLine →
      ∀ᶠ v : Place K in cofinite, ∀ [Fact (norm v).Prime] (V : ValuationSubring ℂ) (γ : Gal(ℂ/K)),
        RingHom.ker ((residue V).comp (integerEmbedding V (algebraMap K ℂ))) = v.asIdeal →
        AbsoluteFrobAt v V γ → C.Word γ (norm v) (finiteNorm B (IdeleGroup.finitePrimeIdele v).2) := by
  let := CMReflex.isCMField hB
  let := cmTypeOfHalfRow (typeRow_halfRow B hB)
  intro G C line
  have large : ∀ᶠ p : ℕ in cofinite, ∀ σ : Gal(T/K),
      Ideal.absNorm (Ideal.span {C.returnFactor σ}) < p := by
    rw [Nat.cofinite_eq_atTop, eventually_all]
    exact fun _ ↦ eventually_gt_atTop _
  filter_upwards [eventually_typeIdeal_at_prime hB G, eventually_place_norm K large,
    eventually_place_norm K (C.eventually_compare_frobenius_estimate line (Fintype.card Gal(T/K)))]
    with v typeIdeal big estimate
  intro prime V γ hv hγ
  have := charP_of_prime_norm_center hv
  let σ := γ.restrictNormal T
  obtain ⟨J, hJ, hn, dvd⟩ := typeIdeal V hv
  obtain ⟨a, d, frob, hd, he, -, harch⟩ := estimate V σ pow_card_eq_one (hγ.base_identity T)
    (C.returnFactor σ) (C.returnFactor_spec σ)
  have ha : a ≠ 0 := by
    intro hz
    rw [hz, zero_pow Fintype.card_pos.ne'] at he
    exact mul_ne_zero (C.returnFactor_ne σ) hd he.symm
  exact ⟨Integral.of_fractionalIdeal hJ, a, ha,
    certificate_of_frob_estimate prime.out ha hd he hJ hn (dvd a (C.back σ) frob) harch (big σ),
    C.actsAway_of_absoluteFrobAt hγ frob⟩

#print axioms charP_of_prime_norm_center
#print axioms eventually_word_of_absoluteFrobAt
end TorsionFields.Geometry.CMModel
