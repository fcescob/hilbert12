import Universal.Haar
import Universal.Analytic

/-! Sections 4–6 in normalized Haar form. The analytic coefficient of a
block equals its literal word sum. The resolvent of any abelian element
agrees with the finite coefficient of its normalized trace. -/
noncomputable section
namespace TorsionFields.Fourier
open IntermediateField Finset Filter Module Hilbert12
open scoped Classical ComplexConjugate Topology

variable {K : Type} [Field K] [Algebra K ℂ]

section Trace
variable {L : IntermediateField K ℂ} [FiniteDimensional K L] [IsAbelianGalois K L]

def inflate (ψ : Gal(L/K) →* ℂ) : Gal(KAb K/K) →* ℂ :=
  ψ.comp (restrictContained (abelian_le_KAb L))

omit [FiniteDimensional K L] in
lemma lift_inflate (ψ : Gal(L/K) →* ℂ) (σ : Gal(ℂ/K)) :
    lift (inflate ψ) σ = ψ (σ.restrictNormal L) := by
  unfold lift inflate
  rw [MonoidHom.comp_apply]
  apply congrArg ψ
  refine AlgEquiv.ext fun a => Subtype.ext ?_
  rw [restrictContained_apply_coe,AlgEquiv.restrictNormal_apply,AlgEquiv.restrictNormal_apply]
  rfl

lemma continuous_inflate (ψ : Gal(L/K) →* ℂ) : Continuous (inflate ψ) := by
  let β := finBasis K L
  let i := inclusion (abelian_le_KAb L)
  let p := restrictContained (abelian_le_KAb L)
  refine continuous_iff_continuousAt.mpr fun g => ?_
  refine (continuousAt_const (y := inflate ψ g)).congr_of_eventuallyEq ?_
  filter_upwards [eventually_all.mpr fun j => eventually_fixed (i (β j)) g] with h hh
  have he : (p h).toLinearMap = (p g).toLinearMap := by
    refine β.ext fun j => Subtype.ext ?_
    change (p h (β j) : ℂ) = (p g (β j) : ℂ)
    unfold p
    rw [restrictContained_apply_coe,restrictContained_apply_coe,show h _ = _ from hh j]
  exact congrArg ψ (show p h = p g from AlgEquiv.ext fun a => LinearMap.congr_fun he a)

/-- The coefficient of the trace of *any* abelian element, not just of the special values. -/
theorem resolvent_trace (ψ : Gal(L/K) →* ℂ) (y : KAb K) :
    resolvent (inflate ψ) y = coeff (projected L y) ψ := by
  let E := K⟮(y:ℂ)⟯
  have hy := abelian_algebraic (mem_KAb.mp y.property)
  obtain ⟨hfin,hab⟩ := finite_abelian_of_complex_commute hy (commute_of_mem_abelian _ y.property)
  let _ : CommGroup Gal(L/K) := {mul_comm := mul_comm'}
  let _ : CommGroup Gal(E/K) := {mul_comm := mul_comm'}
  let p : Gal(ℂ/K) →* Gal(L/K) × Gal(E/K) :=
    (AlgEquiv.restrictNormalHom L).prod (AlgEquiv.restrictNormalHom E)
  let _ := Fintype.ofFinite p.range
  let π := (MonoidHom.fst _ _).comp p.range.subtype
  let v (g : p.range) : ℂ := (g.val.2 (AdjoinSimple.gen K (y:ℂ)) : ℂ)
  have hv (σ : Gal(ℂ/K)) : σ (y:ℂ) = v (p.rangeRestrict σ) :=
    (AlgEquiv.restrictNormal_apply E σ (AdjoinSimple.gen K (y:ℂ))).symm
  exact (resolvent_finite _ (continuous_inflate ψ) p.rangeRestrict p.rangeRestrict_surjective
    (ψ.comp π) (lift_inflate ψ) y v hv).trans
    (coeff_of_quotient p.rangeRestrict p.rangeRestrict_surjective π (fun _ => rfl) hy hv ψ).symm

/-- Different characters may first occur at different levels. -/
theorem mean_of_occurrences {x : K} (hx : ‖algebraMap K ℂ x‖ < 1)
    {n : ℕ} [NeZero n] (hc : ∀ ψ : Gal(L/K) →* ℂ, ∃ k, 2 ≤ k ∧ k ≤ n ∧
      Occurs x k (fun σ => ψ (σ.restrictNormal L))) :
    TraceConclusion L (primitiveMean (algebraMap K ℂ x) n) := by
  obtain ⟨R,_,_,⟨M⟩⟩ := exists_model x hx L n
  have ha := isAlgebraic_primitiveMean n x hx
  refine traceConclusion_of_positive ha (commute_primitiveMean n x hx) ?_
  intro ψ
  rw [M.coeff_projected ha (M.map_primitiveMean hx)]
  exact M.coeff_avg_pos_of_occurs hx ψ (hc ψ)
end Trace

variable {x : K} (hx : ‖algebraMap K ℂ x‖ < 1)

lemma torsion_mem {q : ℂ} (hq : q ∈ torsion) : q ∈ KAb K := by
  obtain ⟨n,hn,h⟩ := hq
  let _ : NeZero n := ⟨hn.ne'⟩
  have ha : IsAlgebraic K q := (IsIntegral.of_pow hn
    (show IsIntegral K (q^n) by rw [h]; exact isIntegral_one)).isAlgebraic
  have hc (σ τ : Gal(ℂ/K)) : σ (τ q) = τ (σ q) := by
    change σ.toRingEquiv (τ.toRingEquiv q) = τ.toRingEquiv (σ.toRingEquiv q)
    rw [cyc_spec τ.toRingEquiv h,map_pow,cyc_spec σ.toRingEquiv h,map_pow,
      cyc_spec τ.toRingEquiv h,pow_right_comm]
  obtain ⟨_,_⟩ := finite_abelian_of_complex_commute ha hc
  exact abelian_le_KAb K⟮q⟯ (mem_adjoin_simple_self _ _)

include hx in
lemma block_mem (k : ℕ) : B k (algebraMap K ℂ x) 1 ∈ KAb K := by
  let z := B k (algebraMap K ℂ x) 1
  have hc (σ τ : Gal(ℂ/K)) : σ (τ z) = τ (σ z) := by
    change (σ * τ) z = (τ * σ) z
    unfold z
    rw [B_orbit x hx,B_orbit x hx]
    refine sum_congr rfl fun u _ => congrArg (weight (algebraMap K ℂ x) u * ·) ?_
    change modeHom x hx u (σ * τ) = modeHom x hx u (τ * σ)
    rw [map_mul,map_mul,mul_comm]
  obtain ⟨_,_⟩ := finite_abelian_of_complex_commute (isAlgebraic_B x hx k) hc
  exact abelian_le_KAb K⟮z⟯ (mem_adjoin_simple_self _ _)

variable [NumberField K] (χ : Gal(KAb K/K) →* ℂ) (hχ : Continuous χ)

include hχ in
theorem resolvent_block {k : ℕ} (hk : 2 ≤ k) :
    resolvent χ ⟨_,block_mem hx k⟩ = blockCoefficient x (lift χ) k := by
  let _ : NeZero k := ⟨by omega⟩
  obtain ⟨L,_,_,R,_,_,M,ψ,he⟩ := read χ hχ hx k
  let j : Levels k := ⟨k,mem_Icc.mpr ⟨hk,le_rfl⟩⟩
  let w := fun u : Word k => weight (algebraMap K ℂ x) u
  let f (r : R) := ∑ u, w u * M.modeAt j u r
  have hf (σ : Gal(ℂ/K)) : σ (B k (algebraMap K ℂ x) 1) = f (M.read σ) := by
    simp only [B_orbit x hx,f,M.mode_read,w]
  rw [resolvent_finite χ hχ M.read M.onto ψ he _ f hf]
  change Hilbert12.resolvent f ψ / (Fintype.card R:ℂ) = _
  rw [Hilbert12.resolvent_expansion (χ := M.modeAt j) (c := w) (fun _ => rfl) ψ,
    mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),sum_filter]
  refine sum_congr rfl fun u _ => ?_
  unfold matchWeight
  have hm := mode_eq_iff (lift χ) M ψ he j u
  by_cases h : M.modeAt j u = ψ
  · rw [ite_eq_left h,ite_eq_left (hm.mp h)]
  · rw [ite_eq_right h,ite_eq_right (mt hm.mpr h)]

include hx hχ in
theorem positive_limit (hxgen : ℚ⟮x⟯ = ⊤) (hc : D x ≤ χ.ker) :
    0 < l (asymptoticConstant x (lift χ)) := by
  have ho := (exact_eventual_support hxgen hx χ hχ).1.mp hc
  obtain ⟨J,hJ,hocc⟩ := ((eventually_ge_atTop 2).and ho).exists
  exact (margin_pos hJ).trans_le (limit_lower (lift χ) hx hJ hocc)

end TorsionFields.Fourier
