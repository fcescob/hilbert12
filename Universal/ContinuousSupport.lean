import Universal.FixedField
import Universal.Coverage

/-! Exact eventual support for continuous characters of the maximal abelian extension. -/

noncomputable section
namespace TorsionFields
open Filter IntermediateField
open scoped Topology

/-- Squaring expands the distance from `1` by at least `3/2` inside this ball,
so a subgroup whose entire image lies in the ball acts trivially. -/
private lemma ker_of_small_image {G : Type} [Group G] (χ : G →* ℂ) (H : Subgroup G)
    (h : ∀ g ∈ H, ‖χ g - 1‖ < 1 / 2) : H ≤ χ.ker := by
  have bound (n : ℕ) (g : G) (hg : g ∈ H) : ‖χ g - 1‖ ≤ (2 / 3 : ℝ) ^ n := by
    induction n generalizing g with
    | zero => exact (h g hg).le.trans (by norm_num)
    | succ n ih =>
      have hlarge : 3 / 2 ≤ ‖χ g + 1‖ := by
        have ht := norm_sub_le (χ g + 1) (χ g - 1)
        rw [show χ g + 1 - (χ g - 1) = 2 by ring] at ht
        norm_num at ht
        linarith [h g hg]
      have hs := ih (g ^ 2) (H.pow_mem hg 2)
      rw [map_pow, show χ g ^ 2 - 1 = (χ g + 1) * (χ g - 1) by ring, norm_mul] at hs
      rw [pow_succ]
      linarith [mul_le_mul_of_nonneg_right hlarge (norm_nonneg (χ g - 1))]
  intro g hg
  rw [MonoidHom.mem_ker]
  by_contra hn
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr (sub_ne_zero.mpr hn))
    (by norm_num : (2 / 3 : ℝ) < 1)
  exact hn.not_ge (bound n g hg)

/-- A continuous character factors through restriction to a finite abelian subfield
of `ℂ`. The Krull neighbourhood basis supplies a pointwise stabilizer in its kernel. -/
theorem finite_character {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    (χ : Gal(KAb K/K) →* ℂ) (hχ : Continuous χ) :
    ∃ (L : IntermediateField K ℂ) (_ : FiniteDimensional K L) (_ : IsAbelianGalois K L)
      (ψ : Gal(L/K) →* ℂ), ∀ σ : Gal(ℂ/K),
        χ (σ.restrictNormal (KAb K)) = ψ (σ.restrictNormal L) := by
  have hb : χ ⁻¹' Metric.ball 1 (1 / 2) ∈ 𝓝 (1 : Gal(KAb K/K)) :=
    hχ.continuousAt.preimage_mem_nhds (by rw [map_one]; exact Metric.ball_mem_nhds _ (by norm_num))
  obtain ⟨E,hE,hsub⟩ := (krullTopology_mem_nhds_one_iff K (KAb K) _).mp hb
  have hker : E.fixingSubgroup ≤ χ.ker := by
    apply ker_of_small_image
    intro g hg
    rw [← dist_eq_norm]
    exact Metric.mem_ball.mp (hsub hg)
  let L := E.map (KAb K).val
  have hfin : FiniteDimensional K L :=
    LinearEquiv.finiteDimensional (E.equivMap (KAb K).val).toLinearEquiv
  have hab : IsAbelianGalois K L := by
    apply isAbelianGalois_of_complex_commute
    rintro _ ⟨a,_,rfl⟩
    exact commute_of_mem_abelian (KAb K) a.property
  let ρ : Gal(ℂ/K) →* ℂ := χ.comp (AlgEquiv.restrictNormalHom (KAb K))
  have hk : (AlgEquiv.restrictNormalHom L : Gal(ℂ/K) →* Gal(L/K)).ker ≤ ρ.toHomUnits.ker := by
    rw [L.restrictNormalHom_ker, MonoidHom.ker_toHomUnits]
    intro σ hσ
    change σ.restrictNormal (KAb K) ∈ χ.ker
    apply hker
    refine (E.mem_fixingSubgroup_iff _).mpr fun z hz => Subtype.ext ?_
    rw [AlgEquiv.restrictNormal_apply]
    exact (L.mem_fixingSubgroup_iff _).mp hσ _ ⟨z,hz,rfl⟩
  let ψ := MonoidHom.liftOfSurjective (AlgEquiv.restrictNormalHom L)
    (complex_restrict_surjective L) ⟨ρ.toHomUnits,hk⟩
  refine ⟨L,hfin,hab,(Units.coeHom ℂ).comp ψ,fun σ => ?_⟩
  have hψ : ψ (σ.restrictNormal L) = ρ.toHomUnits σ := MonoidHom.liftOfRightInverse_comp_apply ..
  exact (congrArg Units.val hψ).symm

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {x : K}

lemma D_le_ker_iff_evenAtSmall (χ : Gal(KAb K/K) →* ℂ) :
    D x ≤ χ.ker ↔ EvenAtSmall x (fun σ => χ (σ.restrictNormal (KAb K))) := by
  have pair (v w : K →+* ℝ) : conjugation v * conjugation w ∈ χ.ker ↔
      χ (conjugation v) = χ (conjugation w) := by
    have hinv : (conjugation w)⁻¹ = conjugation w :=
      inv_eq_of_mul_eq_one_right (by rw [← sq,conjugation_sq])
    rw [← χ.div_mem_ker_iff,div_eq_mul_inv,hinv]
  constructor
  · intro h v w hv hw σ τ hσ hτ
    dsimp only
    rw [← conjugation_eq hσ,← conjugation_eq hτ]
    exact (pair v w).mp (h (Subgroup.subset_closure ⟨(⟨v,hv⟩,⟨w,hw⟩),rfl⟩))
  · intro h
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨⟨v,w⟩,rfl⟩
    exact (pair v.val w.val).mpr (h _ _ v.property w.property _ _
      (exists_realAction v.val).choose_spec (exists_realAction w.val).choose_spec)

lemma D_le_ker_of_occurs {χ : Gal(KAb K/K) →* ℂ} {k : ℕ}
    (h : Occurs x k (fun σ => χ (σ.restrictNormal (KAb K)))) : D x ≤ χ.ker := by
  obtain ⟨u,hu⟩ := h
  apply (D_le_ker_iff_evenAtSmall χ).mpr
  intro v w hv hw σ τ hσ hτ
  exact (hu σ).trans ((mode_evenAtSmall x u v w hv hw σ τ hσ hτ).trans (hu τ).symm)

/-- Exact eventual support: a continuous character trivial on `D x` occurs at
every sufficiently large level, and every other character is absent at all levels. -/
theorem exact_eventual_support (hgen : ℚ⟮x⟯ = ⊤) (hx : ‖algebraMap K ℂ x‖ < 1)
    (χ : Gal(KAb K/K) →* ℂ) (hχ : Continuous χ) :
    (D x ≤ χ.ker ↔ ∀ᶠ k in atTop, Occurs x k (fun σ => χ (σ.restrictNormal (KAb K)))) ∧
    (¬ D x ≤ χ.ker → ∀ k, ¬ Occurs x k (fun σ => χ (σ.restrictNormal (KAb K)))) := by
  refine ⟨⟨fun h => ?_,fun h => D_le_ker_of_occurs h.exists.choose_spec⟩,
    fun h _ ho => h (D_le_ker_of_occurs ho)⟩
  obtain ⟨L,_,_,ψ,hψ⟩ := finite_character χ hχ
  obtain ⟨n,a,ha⟩ := Transfer.word_exists ψ
  exact occurs_of_supplied (Transfer.supplied a (fun σ => (hψ σ).trans (ha σ))
    ((D_le_ker_iff_evenAtSmall χ).mp h)) (small_representatives hgen) hx

end TorsionFields
