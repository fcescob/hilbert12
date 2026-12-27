import Research.Geometry.CharacterLift
import Research.Geometry.ConductorPowerCharacters

/-! Simultaneous convergence of the conjugates detects every conductor depth above `p`. -/
noncomputable section
namespace TorsionFields.Geometry
open Hilbert12 NumberField IsDedekindDomain Filter
open scoped Classical Topology

variable {K D : Type} [Field K] [NumberField K] [Field D] [NumberField D]
  {p : ℕ} [Fact p.Prime] {m : Modulus K} {A : Type*} {l : Filter A}
  (ι : D →+* ℚ_[p]) (j : Emb K → K →ₐ[ℚ] D)

namespace ConductorPower

private theorem trace_cast_eq_sum (hj : Function.Injective j) (x : K) :
    (Algebra.trace ℚ K x : D) = ∑ τ, j τ x := by
  let ρ : Emb D := IsAlgClosed.lift
  let i : Emb K → Emb K := fun τ => ρ.comp (j τ)
  have hi : Function.Injective i := fun _ _ h =>
    hj (AlgHom.ext fun y => ρ.injective (DFunLike.congr_fun h y))
  let e := Equiv.ofBijective i (Finite.injective_iff_bijective.mp hi)
  apply ρ.injective
  rw [map_ratCast, ← eq_ratCast (algebraMap ℚ ℂ), trace_eq_sum_embeddings, map_sum]
  exact (e.sum_comp (fun τ => τ x)).symm

/-- The trace pairing expresses any rational coordinate as a fixed linear
combination of the conjugates. The coefficients need not be integral at `p`. -/
theorem tendsto_rat_linearForm (hj : Function.Injective j) {x : A → K}
    (h : ∀ τ, Tendsto (fun a => ι (j τ (x a))) l (𝓝 0)) (g : K →ₗ[ℚ] ℚ) :
    Tendsto (fun a => (g (x a) : ℚ_[p])) l (𝓝 0) := by
  obtain ⟨c, hc⟩ := ((Algebra.traceForm ℚ K).toDual (traceForm_nondegenerate ℚ K)).surjective g
  have hg (y : K) : (g y : ℚ_[p]) = ∑ τ, ι (j τ c) * ι (j τ y) := by
    have he : Algebra.trace ℚ K (c * y) = g y := DFunLike.congr_fun hc y
    rw [← he, ← map_ratCast ι, trace_cast_eq_sum j hj, map_sum]
    simp only [map_mul]
  simpa only [hg, mul_zero, Finset.sum_const_zero] using
    tendsto_finsetSum (f := fun τ a => ι (j τ c) * ι (j τ (x a)))
      (a := fun τ => ι (j τ c) * 0) Finset.univ (fun τ _ => (h τ).const_mul (ι (j τ c)))

private theorem valuation_rat_le_one (v : HeightOneSpectrum (𝓞 K)) (hv : (p : 𝓞 K) ∈ v.asIdeal)
    {q : ℚ} (hq : ‖(q : ℚ_[p])‖ ≤ 1) : v.valuation K (q : K) ≤ 1 := by
  rw [Padic.norm_rat_le_one_iff_padicValuation_le_one, Rat.padicValuation_le_one_iff] at hq
  have hc : IsCoprime (p : 𝓞 K) (q.den : 𝓞 K) := by
    simpa only [map_natCast] using
      ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hq).isCoprime.map (Int.castRingHom (𝓞 K))
  have hd := HeightOneSpectrum.intValuation_eq_one_iff.mpr
    (Ideal.IsPrime.notMem_of_isCoprime_of_mem hc hv)
  rw [Rat.cast_def, map_div₀, ← map_intCast (algebraMap (𝓞 K) K),
    ← map_natCast (algebraMap (𝓞 K) K) q.den, v.valuation_of_algebraMap,
    v.valuation_of_algebraMap, hd, div_one]
  exact v.intValuation_le_one _

/-- If all conjugates converge to one, then for each `N`, `(x - 1) / p^N`
eventually has `p`-integral rational coordinates in an integral basis.
This gives the required bound at every prime above `p` simultaneously. -/
theorem eventually_atPrime_of_tendsto_embeddings (hj : Function.Injective j) {x : A → K}
    (h : ∀ τ, Tendsto (fun a => ι (j τ (x a))) l (𝓝 1)) (N : ℕ) :
    ∀ᶠ a in l, AtPrime p N (x a) := by
  let y (a : A) := (x a - 1) / (p : K) ^ N
  have hy (τ : Emb K) : Tendsto (fun a => ι (j τ (y a))) l (𝓝 0) := by
    simpa only [y, map_div₀, map_sub, map_one, map_pow, map_natCast, sub_self, zero_div] using
      ((h τ).sub_const 1).div_const ((p : ℚ_[p]) ^ N)
  have hcoord : ∀ᶠ a in l, ∀ i, ‖((integralBasis K).repr (y a) i : ℚ_[p])‖ < 1 := by
    apply eventually_all.mpr
    intro i
    exact (tendsto_rat_linearForm ι j hj hy ((integralBasis K).coord i)).norm.eventually_lt_const
      (by rw [norm_zero]; exact zero_lt_one)
  filter_upwards [hcoord] with a ha
  intro v hv
  have hyv : v.valuation K (y a) ≤ 1 := by
    rw [← (integralBasis K).sum_repr (y a)]
    apply Valuation.map_sum_le
    intro i _
    rw [Rat.smul_def, integralBasis_apply, map_mul, v.valuation_of_algebraMap]
    exact (mul_le_of_le_one_right zero_le (v.intValuation_le_one _)).trans
      (valuation_rat_le_one v hv (ha i).le)
  have he : x a - 1 = y a * (p : K) ^ N :=
    (div_mul_cancel₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))).symm
  rw [he, map_mul]
  apply (mul_le_of_le_one_left zero_le hyv).trans
  rw [← map_natCast (algebraMap (𝓞 K) K), ← map_pow, v.valuation_of_algebraMap,
    v.intValuation_le_pow_iff_mem]
  exact Ideal.pow_mem_pow hv N

end ConductorPower

variable (hm : m.finite ≤ Ideal.span {(p : 𝓞 K)})

namespace RankTest

/-- Filter form, valid without a nontriviality assumption on the filter. -/
theorem eventually_atPrime_of_tendsto_rayTuple (hj : Function.Injective j)
    {x : A → principalRayUnits m} (h : Tendsto (rayTuple ι j hm ∘ x) l (𝓝 1)) (N : ℕ) :
    ∀ᶠ a in l, ConductorPower.AtPrime p N (x a).val.val := by
  refine ConductorPower.eventually_atPrime_of_tendsto_embeddings ι j hj ?_ N
  intro τ
  simp_rw [rayTuple_apply ι j hm]
  have hu : Continuous (fun u : U p => (u.val.val : ℚ_[p])) :=
    PadicInt.isOpenEmbedding_coe.continuous.comp U.continuous_val
  exact (hu.tendsto 1).comp (tendsto_pi_nhds.mp h τ)

/-- Every conductor depth above `p` holds on a tuple neighborhood of one. -/
theorem eventually_atPrime_rayTuple (hj : Function.Injective j) (N : ℕ) :
    ∀ᶠ α in comap (rayTuple ι j hm) (𝓝 1), ConductorPower.AtPrime p N α.val.val :=
  eventually_atPrime_of_tendsto_rayTuple ι j hm hj (x := id) tendsto_comap N

theorem rayTuple_comap_neBot : (comap (rayTuple ι j hm) (𝓝 1)).NeBot := by
  refine comap_neBot_iff.mpr fun s hs => ⟨1, ?_⟩
  rw [map_one]
  exact mem_of_mem_nhds hs

end RankTest

/-- Apply the local conductor estimates directly to the tuple filter. -/
theorem ConductorPower.PrimeSmall.eventually_rayTuple (hj : Function.Injective j)
    {P : principalRayUnits m → Prop} (h : ConductorPower.PrimeSmall p P) :
    ∀ᶠ α in comap (RankTest.rayTuple ι j hm) (𝓝 1), P α := by
  obtain ⟨N, hN⟩ := h
  exact (RankTest.eventually_atPrime_rayTuple ι j hm hj N).mono hN

#print axioms ConductorPower.tendsto_rat_linearForm
#print axioms ConductorPower.eventually_atPrime_of_tendsto_embeddings
#print axioms RankTest.eventually_atPrime_of_tendsto_rayTuple
#print axioms RankTest.eventually_atPrime_rayTuple
#print axioms RankTest.rayTuple_comap_neBot
#print axioms ConductorPower.PrimeSmall.eventually_rayTuple
end TorsionFields.Geometry
