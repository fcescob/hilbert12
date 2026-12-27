import Research.Geometry.OpenDisk
import Research.Geometry.JetLimits
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Topology.Instances.Matrix

/-! A dense set of primes of the complete disk tests the full linear part
of an endomorphism. The tests need not be fibres over the origin. -/
noncomputable section
namespace TorsionFields.Geometry.OpenDisk
open IsLocalRing MvPowerSeries PrimeSpectrum Filter Rigidity.Chart Rigidity.InverseSpectrum
open scoped Topology

variable {O J : Type} [CommRing O] [IsLocalRing O] [Fintype J]

/-- Separate scalar powers from the square of the augmentation ideal. -/
private lemma linear_mem {n : ℕ} {u : R O J} (hu : u ∈ maximalIdeal (R O J) ^ (n + 2))
    (j : J) : coeff (Finsupp.single j 1) u ∈ maximalIdeal O ^ n := by
  rw [Disk.series_maximalIdeal_eq] at hu
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (Ideal.sup_pow_add_le_pow_sup_pow hu)
  rw [← Ideal.map_pow] at ha
  rw [Disk.mem_span_X_pow_iff, truncTotalAlgHom_apply, Ideal.Quotient.eq_zero_iff_mem,
    MvPolynomial.mem_pow_idealOfVars_iff'] at hb
  have hd : (Finsupp.single j (1 : ℕ)).degree < 2 := by rw [Finsupp.degree_single]; decide
  rw [map_add, ← coeff_truncTotal b hd, hb _ hd, add_zero]
  exact coeff_mem_of_mem_map_C ha _

variable [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O] [Finite (ResidueField O)]
  [DecidableEq J] {S : Set (PrimeSpectrum (R O J))}

/-- One finite subset controls all entries, uniformly in the endomorphism. -/
theorem finite_tests_jacobian (hS : vanishingIdeal S = ⊥) (n : ℕ) :
    ∃ t : Finset (PrimeSpectrum (R O J)), ↑t ⊆ S ∧ ∀ g : R O J →ₐ[O] R O J,
      (∀ P ∈ t, ∀ u, g u - u ∈ P.asIdeal) → ∀ i j,
      jacobian (fun k => g (X k)) i j - (1 : Matrix J J O) i j ∈ maximalIdeal O ^ n := by
  have : IsLocalHom (constantCoeff : R O J →+* O) := ⟨fun _ => isUnit_iff_constantCoeff.mpr⟩
  have : Finite (ResidueField (R O J)) :=
    Finite.of_injective _ (ResidueField.map (constantCoeff : R O J →+* O)).injective
  have : IsAdicComplete (maximalIdeal (R O J)) (R O J) := Disk.series_isAdicComplete
  obtain ⟨s, k, hs⟩ := finite_tests_for_iInf (fun P : S => P.val.asIdeal) (n + 2)
  have hbot : (⨅ P : S, P.val.asIdeal) = ⊥ := by rw [iInf_subtype]; exact hS
  rw [hbot, bot_sup_eq] at hs
  let e := Function.Embedding.subtype (· ∈ S)
  refine ⟨s.map e, ?_, fun g hg i j => ?_⟩
  · intro P hP
    obtain ⟨Q, _, rfl⟩ := Finset.mem_map.mp hP
    exact Q.property
  · rw [← jacobian_X, jacobian_apply, jacobian_apply, ← map_sub]
    exact linear_mem (hs _ fun P hP => Submodule.mem_sup_left
      (hg _ (Finset.mem_map_of_mem e hP) (X i))) j

/-- In particular, fixation of the first test list forces an invertible
Jacobian over the coefficient ring itself. -/
theorem finite_tests_isUnit_jacobian (hS : vanishingIdeal S = ⊥) :
    ∃ t : Finset (PrimeSpectrum (R O J)), ↑t ⊆ S ∧ ∀ g : R O J →ₐ[O] R O J,
      (∀ P ∈ t, ∀ u, g u - u ∈ P.asIdeal) → IsUnit (jacobian fun k => g (X k)) := by
  obtain ⟨t, ht, h⟩ := finite_tests_jacobian hS 1
  refine ⟨t, ht, fun g hg => ?_⟩
  have he : (jacobian fun k => g (X k)).map (residue O) = 1 := by
    rw [← Matrix.map_one (residue O) (map_zero _) (map_one _)]
    apply Matrix.ext
    intro i j
    rw [Matrix.map_apply, Matrix.map_apply, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
    simpa only [pow_one] using h g hg i j
  rw [Matrix.isUnit_iff_isUnit_det, ← residue_ne_zero_iff_isUnit, RingHom.map_det,
    RingHom.mapMatrix_apply, he, Matrix.det_one]
  exact one_ne_zero

/-- Only pointwise eventual fixation on the dense set is needed. The map
into the normed extension is assumed bounded on integral elements. -/
theorem tendsto_jacobian {p : ℕ} [Fact p.Prime] {F : Type*} [NormedField F] [NormedAlgebra ℚ_[p] F]
    {α : Type*} {l : Filter α} (hS : vanishingIdeal S = ⊥) (hp : maximalIdeal O = Ideal.span {(p : O)})
    (ρ : O →+* F) (hρ : ∀ x, ‖ρ x‖ ≤ 1) (g : α → (R O J →ₐ[O] R O J))
    (hfix : ∀ P ∈ S, ∀ᶠ a in l, ∀ u, g a u - u ∈ P.asIdeal) :
    Tendsto (fun a => (jacobian fun j => g a (X j)).map ρ) l (𝓝 1) := by
  have hsmall : ‖(p : F)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] F), norm_algebraMap']
    exact Padic.norm_p_lt_one
  rw [← Matrix.map_one ρ (map_zero _) (map_one _)]
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hsmall
  obtain ⟨t, ht, h⟩ := finite_tests_jacobian hS n
  have htest : ∀ᶠ a in l, ∀ P ∈ t, ∀ u, g a u - u ∈ P.asIdeal :=
    (eventually_all_finset t).mpr fun P hP => hfix P (ht hP)
  filter_upwards [htest] with a ha
  have hc := h (g a) ha i j
  rw [hp, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hc
  obtain ⟨x, hx⟩ := hc
  rw [dist_eq_norm, Matrix.map_apply, Matrix.map_apply, ← map_sub, hx, map_mul, map_pow,
    map_natCast, norm_mul, norm_pow]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) (hρ x)) hn

#print axioms finite_tests_jacobian
#print axioms finite_tests_isUnit_jacobian
#print axioms tendsto_jacobian
end TorsionFields.Geometry.OpenDisk
