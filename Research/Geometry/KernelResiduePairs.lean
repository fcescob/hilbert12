import Research.Geometry.KernelResidueGlobal
import Research.Geometry.OpenCancellation

/-! Simultaneous unpowered approximation on every sufficiently good block.
The bad primes are handled separately by the finite-exponent argument. -/
noncomputable section
namespace TorsionFields.Geometry
open Hilbert12 NyllBridge Filter NumberField ConductorPower
open scoped Classical

namespace KernelResidue
variable {K : Type} [Field K] [NumberField K]

private lemma eventually_coprime {n : ℕ} (hn : 0 < n) :
    ∀ᶠ v : Place ℚ in cofinite, n.Coprime (residueChar v) := by
  have h : {v : Place ℚ | (n : 𝓞 ℚ) ∈ v.asIdeal}.Finite := by
    simp_rw [← Ideal.dvd_span_singleton]
    exact Ideal.finite_factors (Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr hn.ne'))
  filter_upwards [h.eventually_cofinite_notMem] with v hv
  exact ((residueChar_prime v).coprime_iff_not_dvd.mpr fun hd =>
    hv (v.asIdeal.mem_of_dvd (Nat.cast_dvd_cast hd) (residueChar_mem v))).symm

private lemma bezout {G : Type*} [CommGroup G] {m n : ℕ} {a b : ℤ}
    (h : a * (m : ℤ) + b * (n : ℤ) = 1) (u : G) :
    (u ^ m) ^ a * (u ^ n) ^ b = u := by
  conv_rhs => rw [← zpow_one u,← h,zpow_add,mul_comm a,mul_comm b,zpow_mul,zpow_mul,
    zpow_natCast,zpow_natCast]

/-- The two principal corrections have relatively prime exponents. Their
Bézout product preserves *every* integral row identity, including signs. -/
theorem eventually_pairs (K : Type) [Field K] [NumberField K] :
    ∀ᶠ v : Place ℚ in cofinite, ∀ u ∈ blockKernel (allRows K) v, ∀ r : Modulus K,
      ∃ a b : PrimeTo r, KernelRatio (allRows K) (awayId a) (awayId b) ∧
        idealClass r a / idealClass r b = ideleLabel r u := by
  let P := KernelProjector.ofRows (allRows K)
  filter_upwards [eventually_coprime P.exponent_pos,eventually_prime_correction K]
    with v hv ht u hu r
  obtain ⟨α,hα,hk⟩ := P.exists_principal_correction hu.1 r
  obtain ⟨N,β,hβ,hl⟩ := ht u hu r
  obtain ⟨a,b,hab⟩ := (hv.pow_right N).isCoprime
  let U := RayClass.idelePrimeToModulusSubgroup (ideleModulus r)
  apply KernelProjector.pair_of_principal_correction hu.1 r (α := α ^ a * β ^ b)
  · have h := U.mul_mem (U.zpow_mem hα a) (U.zpow_mem hβ b)
    rw [mul_zpow,mul_zpow,mul_mul_mul_comm,bezout hab] at h
    rw [map_mul,map_zpow,map_zpow]
    exact h
  · intro w hw
    change principalWeight id w _ = 1
    rw [map_mul,map_zpow,map_zpow,show principalWeight id w α = 1 from hk w hw,
      hl w hw,one_zpow,one_zpow,one_mul]

#print axioms eventually_pairs
end KernelResidue

theorem Model.Cancels.finiteField_allRows {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    {Y : Model K} (h : Y.Cancels (allRows K)) : FiniteOver Y.finiteField (rowFields (allRows K)) :=
  h.finiteOver_of_pairs Y (fun _ hB => hB) (KernelResidue.eventually_pairs K)

#print axioms Model.Cancels.finiteField_allRows
end TorsionFields.Geometry
