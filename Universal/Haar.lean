import Universal.ContinuousSupport
import Universal.FullSpectrum

/-! Read the finite image averages as integrals for actual continuous characters
of the maximal abelian Galois group, with Haar mass one. -/
noncomputable section
namespace TorsionFields.Fourier
open IntermediateField Finset Filter MeasureTheory Module
open scoped Classical ComplexConjugate Topology

variable {K : Type} [Field K] [Algebra K ℂ]

local instance measurableGal : MeasurableSpace Gal(KAb K/K) := borel _
local instance borelGal : BorelSpace Gal(KAb K/K) := ⟨rfl⟩

abbrev normalized (K : Type) [Field K] [Algebra K ℂ] : Measure Gal(KAb K/K) :=
  Measure.haarMeasure ⊤

instance probability : IsProbabilityMeasure (normalized K) :=
  ⟨Measure.haarMeasure_self (K₀ := ⊤)⟩

lemma eventually_fixed (z : KAb K) (σ : Gal(KAb K/K)) :
    ∀ᶠ τ in 𝓝 σ, τ z = σ z := by
  have h := (stabilizer_isOpen_of_isIntegral (K := K) z).leftCoset σ
  filter_upwards [h.mem_nhds ⟨1,Subgroup.one_mem _,mul_one _⟩] with τ hτ
  obtain ⟨g,hg,rfl⟩ := hτ
  have he : g z = z := hg
  exact congrArg σ he

private lemma continuous_orbit (z : KAb K) (f : KAb K → ℂ) :
    Continuous (fun σ : Gal(KAb K/K) => f (σ z)) := by
  refine continuous_iff_continuousAt.mpr fun σ => ?_
  refine (continuousAt_const (y := f (σ z))).congr_of_eventuallyEq ?_
  exact (eventually_fixed z σ).mono fun _ he => congrArg f he

/-- Quotient averaging does not require the auxiliary quotient itself to be
presented as a subfield. Translate by a lift of each label, then integrate. -/
theorem to_finite {R : Type} [Group R] [Fintype R] (p : Gal(ℂ/K) →* R)
    (hp : Function.Surjective p) {f : Gal(KAb K/K) → ℂ} (hf : Continuous f)
    (v : R → ℂ) (hv : ∀ σ : Gal(ℂ/K), f (σ.restrictNormal (KAb K)) = v (p σ)) :
    (∫ g, f g ∂normalized K) = (∑ r, v r) / (Fintype.card R : ℂ) := by
  choose t ht using hp
  let π := (AlgEquiv.restrictNormalHom (KAb K) : Gal(ℂ/K) →* Gal(KAb K/K))
  let F (r : R) (g : Gal(KAb K/K)) := f (π (t r) * g)
  have hsum (g : Gal(KAb K/K)) : ∑ r, F r g = ∑ r, v r := by
    obtain ⟨σ,rfl⟩ := complex_restrict_surjective (KAb K) g
    refine Fintype.sum_equiv (Equiv.mulRight (p σ)) _ _ fun r => ?_
    change f (π (t r) * π σ) = v (r * p σ)
    rw [← map_mul,show f (π (t r * σ)) = _ from hv _,map_mul,ht]
  have hint (r : R) : Integrable (F r) (normalized K) :=
    integrableOn_univ.mp ((hf.comp (continuous_const.mul continuous_id)).continuousOn.integrableOn_compact
      isCompact_univ)
  rw [eq_div_iff (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  calc
    _ = ∑ r, ∫ g, F r g ∂normalized K := by
      simp only [F,integral_mul_left_eq_self,sum_const,card_univ,nsmul_eq_mul,mul_comm]
    _ = ∫ g, ∑ r, F r g ∂normalized K := (integral_finsetSum _ (fun r _ => hint r)).symm
    _ = _ := by simp [hsum]

def moment (χ : Gal(KAb K/K) →* ℂ) (q : KAb K) (h : ℤ) :=
  ∫ g, χ g * (g q : ℂ) ^ h ∂normalized K

def resolvent (χ : Gal(KAb K/K) →* ℂ) (z : KAb K) :=
  ∫ g, conj (χ g) * (g z : ℂ) ∂normalized K

def lift (χ : Gal(KAb K/K) →* ℂ) (σ : Gal(ℂ/K)) := χ (σ.restrictNormal (KAb K))

lemma resolvent_finite (χ : Gal(KAb K/K) →* ℂ) (hχ : Continuous χ)
    {R : Type} [CommGroup R] [Fintype R] (p : Gal(ℂ/K) →* R) (hp : Function.Surjective p)
    (ψ : R →* ℂ) (he : ∀ σ, lift χ σ = ψ (p σ)) (z : KAb K) (v : R → ℂ)
    (hv : ∀ σ : Gal(ℂ/K), σ (z:ℂ) = v (p σ)) : resolvent χ z = coeff v ψ := by
  have hconj (g : R) : conj (ψ g) = ψ g⁻¹ :=
    (AddChar.map_neg_eq_conj ((AddChar.toMonoidHomEquiv (A := Additive R) (M := ℂ)).symm ψ)
      (Additive.ofMul g)).symm
  have hf := (continuous_star.comp hχ).mul (continuous_orbit z (fun w => w.val))
  refine to_finite p hp hf (fun g => v g * ψ g⁻¹) ?_
  intro σ
  change conj (lift χ σ) * (σ.restrictNormal (KAb K) z : ℂ) = _
  rw [he,hconj,AlgEquiv.restrictNormal_apply,mul_comm,hv]

variable [NumberField K] (χ : Gal(KAb K/K) →* ℂ) (hχ : Continuous χ) {n : ℕ} [NeZero n]

include hχ in
lemma read {x : K} (hx : ‖algebraMap K ℂ x‖ < 1) (n : ℕ) [NeZero n] :
    ∃ (L : IntermediateField K ℂ) (_ : FiniteDimensional K L) (_ : IsAbelianGalois K L)
      (R : Type) (_ : CommGroup R) (_ : Fintype R) (M : Model x L n R) (ψ : R →* ℂ),
      ∀ σ, lift χ σ = ψ (M.read σ) := by
  obtain ⟨L,_,_,η,hη⟩ := finite_character χ hχ
  obtain ⟨R,_,_,⟨M⟩⟩ := exists_model x hx L n
  refine ⟨L,inferInstance,inferInstance,R,inferInstance,inferInstance,M,η.comp M.res,fun σ => ?_⟩
  rw [MonoidHom.comp_apply,M.res_read]
  exact hη σ

include hχ in
theorem mixed_moment (q : KAb K) (hq : IsPrimitiveRoot (q:ℂ) n) (h : ℤ) :
    ‖moment χ q h‖ ≤ (finrank ℚ K:ℝ) * Real.sqrt (n * (Nat.gcd n h.natAbs : ℝ)) / n.totient := by
  obtain ⟨L,_,_,R,_,_,M,ψ,he⟩ := read χ hχ (x := 0) (by simp) n
  obtain ⟨u,hu⟩ := unit_exponent hq
  have hf : Continuous (fun g => χ g * (g q : ℂ)^h) :=
    hχ.mul (continuous_orbit q (fun a => (a:ℂ)^h))
  have hm := to_finite M.read M.onto hf
    (fun r => ψ r * (principal n ^ (M.power r * u).val.val) ^ h) (by
      intro σ
      rw [AlgEquiv.restrictNormal_apply,← he,M.power_read,hu]
      exact congrArg (fun z : ℂ => lift χ σ * z^h)
        (cyc_pow σ.toRingEquiv (principal_primitive n).pow_eq_one u.val))
  rw [moment,hm,Real.sqrt_mul (Nat.cast_nonneg _),← mul_assoc,← div_mul_eq_mul_div]
  exact mixed_gauss_gcd M.power M.power_index_le u ψ h

include hχ in
theorem resolvent_error {x : K} (hx : ‖algebraMap K ℂ x‖ < 1) {q : ℂ}
    (hq : IsPrimitiveRoot q n) (hz : F (algebraMap K ℂ x) q ∈ KAb K) :
    ‖resolvent χ ⟨_,hz⟩ - asymptoticConstant x (lift χ)‖ ≤
      (finrank ℚ K:ℝ) * Real.sqrt n / n.totient * (1 + ∑' k, cost k) ∧
    (finrank ℚ K:ℝ) * Real.sqrt n / n.totient * (1 + ∑' k, cost k) <
      2 * finrank ℚ K * Real.sqrt n / n.totient := by
  obtain ⟨L,_,_,R,_,_,M,ψ,he⟩ := read χ hχ hx n
  obtain ⟨u,rfl⟩ := unit_exponent hq
  have hv := resolvent_finite χ hχ M.read M.onto ψ he ⟨_,hz⟩ (M.eval u) (fun σ => M.map_F hx σ u)
  rw [hv]
  refine ⟨error (lift χ) hx M ψ he M.power_index_le finrank_pos u,?_⟩
  have hp := Nat.totient_pos.mpr (NeZero.pos n)
  have hd : 0 < finrank ℚ K := finrank_pos
  have hpos := div_pos (mul_pos (Nat.cast_pos (α := ℝ) |>.mpr hd)
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n)))) (Nat.cast_pos.mpr hp)
  refine (mul_lt_mul_of_pos_left total_lt hpos).trans_eq ?_
  ring

end TorsionFields.Fourier
