/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.NumberTheory.LFunctions.DedekindZeta.PartialZeta.Basic. -/
module

public import Mathlib
public import TauCeti.Analysis.Meromorphic.Continuation
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Restrict
public import TauCeti.NumberTheory.LSeries.SumCoeff
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Count.Asymptotic

public section

namespace TauCeti.LFunctions

open Asymptotics Filter _root_.NumberField TauCeti.GlobalNumberFields

open scoped nonZeroDivisors Topology

open IsDedekindDomain (HeightOneSpectrum)

variable {K : Type*} [Field K] [NumberField K]

open scoped Classical in

/-- **The indicator of a ray class** on nonzero integral ideals: `1` at an ideal prime to the
finite part of `𝔪` whose ray class is `c`, and `0` elsewhere. The class is read off the prime-to
carrier `integralIdealsPrimeTo 𝔪`, so an ideal sharing a prime with the finite part of `𝔪` has
coefficient `0` in every class. This is a general ideal arithmetic function, not an ideal
weight: the indicator of a nontrivial class is not multiplicative. -/
noncomputable def rayClassCoeff (𝔪 : Modulus K) (c : RayClassGroup 𝔪) :
    IdealArithmeticFunction K := fun I ↦
  if ∃ hI : 𝔪.IsCoprimeTo (I : Ideal (𝓞 K)),
      idealClass 𝔪 ⟨I, Modulus.mem_integralIdealsPrimeTo.mpr hI⟩ = c then 1 else 0

open scoped Classical in

/-- Defining equation of `TauCeti.LFunctions.rayClassCoeff`. -/
theorem rayClassCoeff_apply (𝔪 : Modulus K) (c : RayClassGroup 𝔪) (I : (Ideal (𝓞 K))⁰) :
    rayClassCoeff 𝔪 c I =
      if ∃ hI : 𝔪.IsCoprimeTo (I : Ideal (𝓞 K)),
        idealClass 𝔪 ⟨I, Modulus.mem_integralIdealsPrimeTo.mpr hI⟩ = c then 1 else 0 :=
  (rfl)

open scoped Classical in

/-- At an ideal prime to the modulus, the class indicator tests the ray class of the ideal. -/
theorem rayClassCoeff_apply_of_isCoprimeTo {𝔪 : Modulus K} (c : RayClassGroup 𝔪)
    {I : (Ideal (𝓞 K))⁰} (hI : 𝔪.IsCoprimeTo (I : Ideal (𝓞 K))) :
    rayClassCoeff 𝔪 c I =
      if idealClass 𝔪 ⟨I, Modulus.mem_integralIdealsPrimeTo.mpr hI⟩ = c then 1 else 0 := by
  rw [rayClassCoeff_apply]
  exact if_congr ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hI, h⟩⟩ rfl rfl

/-- At an ideal sharing a prime with the finite part of the modulus, every class indicator
vanishes. -/
@[simp]
theorem rayClassCoeff_apply_of_not_isCoprimeTo {𝔪 : Modulus K} (c : RayClassGroup 𝔪)
    {I : (Ideal (𝓞 K))⁰} (hI : ¬ 𝔪.IsCoprimeTo (I : Ideal (𝓞 K))) :
    rayClassCoeff 𝔪 c I = 0 := by
  rw [rayClassCoeff_apply, ite_eq_right fun ⟨h, _⟩ ↦ hI h]

/-- The class indicator takes values in `{0, 1}`, so it is bounded by `1`. -/
theorem norm_rayClassCoeff_le_one (𝔪 : Modulus K) (c : RayClassGroup 𝔪) (I : (Ideal (𝓞 K))⁰) :
    ‖rayClassCoeff 𝔪 c I‖ ≤ 1 := by
  rw [rayClassCoeff_apply]
  split_ifs <;> simp

/-- **The class indicators sum to the indicator of the ideals prime to the modulus.** Every ideal
prime to the finite part of `𝔪` lies in exactly one ray class, and every other ideal in none. -/
theorem sum_rayClassCoeff (𝔪 : Modulus K) [Fintype (RayClassGroup 𝔪)] :
    ∑ c : RayClassGroup 𝔪, rayClassCoeff 𝔪 c =
      (MultiplicativeIdealWeight.ofBadPrimes (𝔪.support : Set (HeightOneSpectrum (𝓞 K)))
        𝔪.support.finite_toSet).toIdealArithmeticFunction := by
  classical
  funext I
  rw [Finset.sum_apply, MultiplicativeIdealWeight.toIdealArithmeticFunction_apply,
    MultiplicativeIdealWeight.ofBadPrimes_apply]
  by_cases hI : 𝔪.IsCoprimeTo (I : Ideal (𝓞 K))
  · simp_rw [rayClassCoeff_apply_of_isCoprimeTo _ hI]
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _),
      ite_eq_left (Ideal.isPrimeTo_iff.mpr (Modulus.isCoprimeTo_iff.mp hI))]
  · simp_rw [rayClassCoeff_apply_of_not_isCoprimeTo _ hI]
    rw [Finset.sum_const_zero,
      ite_eq_right fun h ↦ hI (Modulus.isCoprimeTo_iff.mpr (Ideal.isPrimeTo_iff.mp h))]

/-- **The finite Euler correction** `∏_{𝔭 ∣ 𝔪₀} (1 - N(𝔭) ^ (-s))`: the Euler factors of `ζ_K`
deleted by coprimality to the finite part `𝔪₀` of `𝔪`. The product runs over `𝔪.support`, the
primes dividing `𝔪₀` (`Modulus.mem_support_iff`). At a real `s > 0` it is `1` only when the finite
part of `𝔪` is trivial (`finiteEulerCorrection_eq_one_iff`). -/
noncomputable def finiteEulerCorrection (𝔪 : Modulus K) (s : ℂ) : ℂ :=
  ∏ 𝔭 ∈ 𝔪.support, (1 - (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-s))

/-- Defining equation of `TauCeti.LFunctions.finiteEulerCorrection`. -/
theorem finiteEulerCorrection_def (𝔪 : Modulus K) (s : ℂ) :
    finiteEulerCorrection 𝔪 s = ∏ 𝔭 ∈ 𝔪.support, (1 - (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-s)) :=
  (rfl)

/-- The trivial modulus deletes no Euler factor. -/
@[simp]
theorem finiteEulerCorrection_one (s : ℂ) : finiteEulerCorrection (Modulus.one K) s = 1 := by
  rw [finiteEulerCorrection_def, Modulus.support_one, Finset.prod_empty]

/-- The norm-regrouped Dirichlet series of a ray class converges absolutely on `Re s > 1`. -/
theorem LSeriesSummable_rayClassCoeff (𝔪 : Modulus K) (c : RayClassGroup 𝔪) {s : ℂ}
    (hs : 1 < s.re) : LSeriesSummable (normCoeff K (rayClassCoeff 𝔪 c)) s :=
  LSeriesSummable_normCoeff K
    (summable_idealTerm_of_bounded_of_one_lt_re (norm_rayClassCoeff_le_one 𝔪 c) hs)

/-- **The sum over the ray classes.** On `Re s > 1` the Dirichlet series of the ray classes of `𝔪`
sum to `ζ_K(s) * finiteEulerCorrection 𝔪 s`: the Dedekind zeta function with the Euler factors at
the primes dividing the finite part of `𝔪` deleted. At a real `s > 1` the correction factor is `1`
exactly when `𝔪.support` is empty (`finiteEulerCorrection_eq_one_iff`). -/
theorem sum_LSeries_rayClassCoeff (𝔪 : Modulus K) [Fintype (RayClassGroup 𝔪)] {s : ℂ}
    (hs : 1 < s.re) :
    ∑ c : RayClassGroup 𝔪, LSeries (normCoeff K (rayClassCoeff 𝔪 c)) s =
      dedekindZeta K s * finiteEulerCorrection 𝔪 s := by
  rw [← LSeries_sum fun c _ ↦ LSeriesSummable_rayClassCoeff 𝔪 c hs]
  have hcoe : ∑ c : RayClassGroup 𝔪, ⇑(normCoeff K (rayClassCoeff 𝔪 c)) =
      ⇑(normCoeff K (∑ c : RayClassGroup 𝔪, rayClassCoeff 𝔪 c)) := by
    funext n
    simp only [Finset.sum_apply, normCoeff_eq_sum_absNormFiber]
    exact Finset.sum_comm
  rw [hcoe, sum_rayClassCoeff, LSeries_ofBadPrimes _ hs, finiteEulerCorrection_def]

/-- **The class-group case.** For the trivial modulus no Euler factor is deleted, and the
Dirichlet series of the ideal classes sum to `ζ_K(s)` on `Re s > 1`. -/
theorem sum_LSeries_rayClassCoeff_one [Fintype (RayClassGroup (Modulus.one K))] {s : ℂ}
    (hs : 1 < s.re) :
    ∑ c : RayClassGroup (Modulus.one K), LSeries (normCoeff K (rayClassCoeff (Modulus.one K) c)) s =
      dedekindZeta K s := by
  rw [sum_LSeries_rayClassCoeff _ hs, finiteEulerCorrection_one, mul_one]

end TauCeti.LFunctions
