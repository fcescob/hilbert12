import Universal.Spectrum

noncomputable section
namespace TorsionFields
open IntermediateField
open scoped Classical BigOperators

variable {K : Type} [Field K] [Algebra K ℂ]

/-- Lift the embeddings in the normalized trace individually to automorphisms fixing `L`. -/
theorem tracePoint_average (L : IntermediateField K ℂ) {z : ℂ} (hz : IsAlgebraic K z) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (τ : ι → Gal(ℂ/K)),
      (∀ i a, a ∈ L → τ i a = a) ∧ (tracePoint L z : ℂ) = 𝔼 i, τ i z := by
  have : FiniteDimensional L L⟮z⟯ := adjoin.finiteDimensional (hz.tower_top L).isIntegral
  choose τ hτ using fun φ : L⟮z⟯ →ₐ[L] ℂ => exists_complex_aut_between L⟮z⟯.val φ
  refine ⟨L⟮z⟯ →ₐ[L] ℂ, inferInstance, ⟨L⟮z⟯.val⟩, fun φ => (τ φ).restrictScalars K,
    fun φ a ha => (τ φ).commutes (⟨a, ha⟩ : L), ?_⟩
  change algebraMap L ℂ (Algebra.trace L L⟮z⟯ (AdjoinSimple.gen L z) / _) = _
  rw [map_div₀, trace_eq_sum_embeddings, map_natCast, Fintype.expect_eq_sum_div_card, AlgHom.card]
  exact congrArg (· / _) (Finset.sum_congr rfl fun φ _ => (hτ φ (AdjoinSimple.gen L z)).symm)

/-- When automorphisms commute on `z`, every summand of the trace belongs to `K(z)`. -/
theorem tracePoint_mem_adjoin (L : IntermediateField K ℂ) {z : ℂ} (hz : IsAlgebraic K z)
    (hc : ∀ σ τ : Gal(ℂ/K), σ (τ z) = τ (σ z)) :
    (tracePoint L z : ℂ) ∈ K⟮z⟯ := by
  obtain ⟨ι, _, _, τ, _, hτ⟩ := tracePoint_average L hz
  rw [hτ, Fintype.expect_eq_sum_div_card]
  refine K⟮z⟯.div_mem (K⟮z⟯.sum_mem fun i _ => ?_) (K⟮z⟯.natCast_mem _)
  refine (mem_iff_fixed_complex K⟮z⟯ (hz.algHom (τ i).toAlgHom)).mpr fun σ hσ => ?_
  exact (hc σ (τ i)).trans (congrArg (τ i) (hσ z (mem_adjoin_simple_self K z)))

/-- Uniform averaging descends through a surjective homomorphism, by translating
on the source and target in the two orders. -/
theorem expect_quotient {R G : Type} [Group R] [Group G] [Fintype R] [Fintype G]
    (π : R →* G) (hπ : Function.Surjective π) (f : G → ℂ) :
    (𝔼 g, f g) = 𝔼 r, f (π r) := by
  calc
    _ = 𝔼 r, 𝔼 g, f (π r * g) := by
      refine (Fintype.expect_const (ι := R) _).symm.trans ?_
      refine Finset.expect_congr rfl fun r _ => ?_
      exact (Fintype.expect_equiv (Equiv.mulLeft (π r)) _ _ fun _ => rfl).symm
    _ = 𝔼 g, 𝔼 r, f (π r * g) := Finset.expect_comm _ _ _
    _ = _ := by
      refine Eq.trans ?_ (Fintype.expect_const (ι := G) _)
      refine Finset.expect_congr rfl fun g _ => ?_
      obtain ⟨s, rfl⟩ := hπ g
      exact Fintype.expect_equiv (Equiv.mulRight s) _ _ fun r => congrArg f (map_mul π r s).symm

/-- Each translation in a fibre leaves the pulled-back character unchanged. -/
private theorem coeff_fibre_average {R G ι : Type} [Group R] [Group G]
    [Fintype R] [Fintype G] [Fintype ι] [Nonempty ι]
    (π : R →* G) (hπ : Function.Surjective π) (t : ι → R) (ht : ∀ i, π (t i) = 1)
    {f : R → ℂ} {h : G → ℂ} (hf : ∀ r, h (π r) = 𝔼 i, f (r * t i)) (χ : G →* ℂ) :
    coeff h χ = coeff f (χ.comp π) := by
  unfold coeff
  rw [← Fintype.expect_eq_sum_div_card, ← Fintype.expect_eq_sum_div_card, expect_quotient π hπ]
  simp_rw [hf, Finset.expect_mul]
  rw [Finset.expect_comm]
  refine Eq.trans ?_ (Fintype.expect_const (ι := ι) _)
  refine Finset.expect_congr rfl fun i _ => ?_
  refine Fintype.expect_equiv (Equiv.mulRight (t i)) _ _ fun r => ?_
  change f (r * t i) * χ (π r)⁻¹ = f (r * t i) * χ (π (r * t i)⁻¹)
  rw [map_inv π, map_mul, ht, mul_one]

/-- The normalized trace projects the orbit onto the characters of the target. -/
theorem coeff_of_quotient {L : IntermediateField K ℂ}
    [FiniteDimensional K L] [IsAbelianGalois K L] {R : Type} [Group R] [Fintype R]
    (p : Gal(ℂ/K) →* R) (hp : Function.Surjective p) (π : R →* Gal(L/K))
    (hπ : ∀ σ, π (p σ) = σ.restrictNormal L)
    {z : ℂ} (hz : IsAlgebraic K z) {f : R → ℂ} (hf : ∀ σ : Gal(ℂ/K), σ z = f (p σ))
    (χ : Gal(L/K) →* ℂ) : coeff (projected L z) χ = coeff f (χ.comp π) := by
  obtain ⟨ι, _, _, τ, hfix, htrace⟩ := tracePoint_average L hz
  have hres : Function.Surjective π := by
    intro g
    obtain ⟨σ, hσ⟩ := complex_restrict_surjective L g
    exact ⟨p σ, (hπ σ).trans hσ⟩
  refine coeff_fibre_average π hres (fun i => p (τ i)) (fun i => ?_) (fun r => ?_) χ
  · exact (hπ (τ i)).trans ((AlgEquiv.restrictNormal_eq_one_iff L (τ i)).mpr (hfix i))
  · obtain ⟨σ, rfl⟩ := hp r
    rw [hπ, projected, AlgEquiv.restrictNormal_apply, htrace,
      Fintype.expect_eq_sum_div_card, map_div₀, map_sum, map_natCast, Fintype.expect_eq_sum_div_card]
    refine congrArg (· / _) (Finset.sum_congr rfl fun i _ => ?_)
    rw [← map_mul, ← hf]
    rfl

theorem Model.coeff_projected {x : K} {L : IntermediateField K ℂ}
    [FiniteDimensional K L] [IsAbelianGalois K L] {n : ℕ} [NeZero n]
    {R : Type} [CommGroup R] [Fintype R] (M : Model x L n R)
    {z : ℂ} (hz : IsAlgebraic K z) {f : R → ℂ} (hf : ∀ σ : Gal(ℂ/K), σ z = f (M.read σ))
    (χ : Gal(L/K) →* ℂ) : coeff (projected L z) χ = coeff f (χ.comp M.res) :=
  coeff_of_quotient M.read M.onto M.res M.res_read hz hf χ

end TorsionFields
