import Research.GridCountDecay
import Mathlib.RingTheory.MvPowerSeries.Evaluation
import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology

/-! Passage from formal power series to the grid estimate. Content and the
initial exponent are chosen in the coefficient DVR, before extending to a
complete DVR containing the grid. The latter is allowed to be ramified. -/

noncomputable section
namespace TorsionFields.Rigidity.GridCount
open scoped Classical Topology
open Finset Filter IsLocalRing IsDiscreteValuationRing MvPowerSeries

variable {σ R S : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
    {m : MonomialOrder σ} {b : σ →₀ ℕ} {f : MvPowerSeries σ R}

/-- The initial exponent of a series after dividing by its content. -/
def InitialAfterContent (m : MonomialOrder σ) (f : MvPowerSeries σ R) (b : σ →₀ ℕ) : Prop :=
  ∃ (d : R) (g : MvPowerSeries σ R), d ≠ 0 ∧ f = C d * g ∧
    Initial m (fun e => coeff e g) b

theorem exists_initial (m : MonomialOrder σ) (hf : f ≠ 0) :
    ∃ b, InitialAfterContent m f b := by
  obtain ⟨d, g, hd, hg, hg₀⟩ := remove_content (fun e => coeff e f)
    ((ne_zero_iff_exists_coeff_ne_zero f).mp hf)
  obtain ⟨b, hb⟩ := exists_minimalFor_of_wellFoundedLT _ m.toSyn hg₀
  refine ⟨b, d, g, hd, ?_, hb⟩
  apply MvPowerSeries.ext
  intro e
  exact (hg e).trans (coeff_C_mul e (show MvPowerSeries σ R from g) d).symm

/-- The same exponent works in every local extension. -/
theorem Initial.map {g : (σ →₀ ℕ) → R} (hg : Initial m g b) (φ : R →+* S)
    [IsLocalHom φ] : Initial m (fun e => φ (g e)) b := by
  have h (e) : residue S (φ (g e)) ≠ 0 ↔ residue R (g e) ≠ 0 := by
    rw [residue_ne_zero_iff_isUnit, residue_ne_zero_iff_isUnit]
    exact ⟨isUnit_of_map_unit φ _, fun hu => hu.map φ⟩
  exact ⟨(h b).mpr hg.prop, fun i hi _ => hg.le ((h i).mp hi)⟩

variable [Fintype σ] {N : ℕ} {x : σ → Fin N → S}

section Topology
variable [TopologicalSpace S]

/-- Every nonzero ideal in an adic DVR is a neighborhood of zero. -/
theorem ideal_mem_nhds (hS : IsAdic (maximalIdeal S)) {I : Ideal S} (hI : I ≠ ⊥) :
    (I : Set S) ∈ 𝓝 (0 : S) := by
  obtain ⟨π, hπ⟩ := exists_irreducible S
  obtain ⟨n, hn⟩ := ideal_eq_span_pow_irreducible hI hπ
  rw [hS.hasBasis_nhds_zero.mem_iff]
  exact ⟨n, trivial, by rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow, hn]⟩

theorem hasEval_of_residue_zero (hS : IsAdic (maximalIdeal S)) {y : σ → S}
    (hy : ∀ i, residue S (y i) = 0) : HasEval y := by
  refine ⟨fun i => ?_, by simp [cofinite_eq_bot]⟩
  rw [IsTopologicallyNilpotent, hS.hasBasis_nhds_zero.tendsto_right_iff]
  intro n _
  filter_upwards [eventually_ge_atTop n] with k hk
  exact Ideal.pow_le_pow_right hk (Ideal.pow_mem_pow ((residue_eq_zero_iff _).mp (hy i)) k)

/-- Finitely many convergent series can be truncated on a common finite set
of exponents to any fixed precision. -/
theorem approximates_of_hasSum [IsTopologicalRing S] (hS : IsAdic (maximalIdeal S))
    {g : (σ →₀ ℕ) → S} {v : (σ → Fin N) → S}
    (hv : ∀ j, HasSum (fun e => g e * power (point x j) e) (v j)) : Approximates x g v := by
  intro D hD e
  have hI : ((Ideal.span {D} * maximalIdeal S : Ideal S) : Set S) ∈ 𝓝 (0 : S) := by
    apply ideal_mem_nhds hS
    exact mul_ne_zero (mt Ideal.span_singleton_eq_bot.mp hD) (not_a_field S)
  have he : ∀ᶠ t : Finset (σ →₀ ℕ) in atTop, ∀ j,
      (∑ k ∈ t, g k * power (point x j) k) - v j ∈ Ideal.span {D} * maximalIdeal S := by
    rw [eventually_all]
    intro j
    have ht : Tendsto (fun t : Finset (σ →₀ ℕ) =>
        ∑ k ∈ t, g k * power (point x j) k) atTop (𝓝 (v j)) := hv j
    have ht' := ht.sub_const (v j)
    rw [sub_self] at ht'
    exact ht'.eventually_mem hI
  exact ((eventually_finset_mem_atTop e).and he).exists

end Topology

variable [UniformSpace R] [IsUniformAddGroup R] [IsTopologicalRing R]
    [UniformSpace S] [IsUniformAddGroup S] [IsTopologicalRing S]
    [IsLinearTopology S S] [CompleteSpace S] [T2Space S] {φ : R →+* S}

omit [IsDomain R] [IsDiscreteValuationRing R] in
theorem approximates_eval₂ (hS : IsAdic (maximalIdeal S)) (hφ : Continuous φ)
    (hx₀ : ∀ i j, residue S (x i j) = 0) (g : MvPowerSeries σ R) :
    Approximates x (fun e => φ (coeff e g)) (fun j => eval₂ φ (point x j) g) := by
  apply approximates_of_hasSum hS
  intro j
  have hy : HasEval (point x j) := hasEval_of_residue_zero hS (fun i => hx₀ i (j i))
  convert hasSum_eval₂ hφ hy g using 1
  funext e
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rfl

/-- Product bound for the actual values of a nonzero formal series, over any
complete adic DVR extending the coefficient DVR by a continuous local embedding. -/
theorem card_nonzero_eval₂ [IsLocalHom φ] (hS : IsAdic (maximalIdeal S)) (hφ : Continuous φ)
    (hφi : Function.Injective φ) (hx : ∀ i, Function.Injective (x i))
    (hx₀ : ∀ i j, residue S (x i j) = 0) (hf : InitialAfterContent m f b) :
    ∏ i, (N - b i) ≤ Fintype.card {j // eval₂ φ (point x j) f ≠ 0} := by
  obtain ⟨d, g, hd, rfl, hg⟩ := hf
  apply (card_nonzero hx hx₀ (approximates_eval₂ hS hφ hx₀ g) (hg.map φ)).trans
  apply Fintype.card_subtype_mono
  intro j hj
  have hy : HasEval (point x j) := hasEval_of_residue_zero hS (fun i => hx₀ i (j i))
  rw [← coe_eval₂Hom hφ hy, map_mul, coe_eval₂Hom, eval₂_C]
  exact mul_ne_zero (fun he => hd (hφi (he.trans (map_zero φ).symm))) hj

end TorsionFields.Rigidity.GridCount
