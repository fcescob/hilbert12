import Research.GridCountMoments
import Mathlib.Data.Finsupp.MonomialOrder
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Ideal.BigOperators

/-! A finite-rank zero estimate on a grid in the residue disk. The only
approximation needed is a common polynomial truncation to any prescribed
nonzero precision. The rank argument takes place in the integral ring. -/

noncomputable section
namespace TorsionFields.Rigidity.GridCount
open scoped Classical
open Finset IsLocalRing IsDiscreteValuationRing

variable {σ R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

/-- Remove the content of any nonzero family, even one indexed by infinitely
many exponents. The common factor can be taken to be one of the values. -/
theorem remove_content {ι : Type*} (r : ι → R) (hr : ∃ i, r i ≠ 0) :
    ∃ (d : R) (s : ι → R), d ≠ 0 ∧ (∀ i, r i = d * s i) ∧
      ∃ i, residue R (s i) ≠ 0 := by
  obtain ⟨i, hi⟩ := exists_minimalFor_of_wellFoundedLT (fun i => r i ≠ 0)
    (fun i => addVal R (r i)) hr
  have hdvd (j : ι) : r i ∣ r j := by
    by_cases hj : r j = 0
    · simp [hj]
    · exact addVal_le_iff_dvd.mp (hi.le hj)
  choose s hs using hdvd
  refine ⟨r i, s, hi.prop, hs, i, ?_⟩
  have he : s i = 1 := mul_left_cancel₀ hi.prop ((hs i).symm.trans (mul_one _).symm)
  simp [he]

/-- Least exponent left in the residue field, in any chosen monomial order. -/
def Initial (m : MonomialOrder σ) (f : (σ →₀ ℕ) → R) (b : σ →₀ ℕ) : Prop :=
  MinimalFor (fun e => residue R (f e) ≠ 0) m.toSyn b

/-- All shifts for which the translated initial monomial fits in the box. -/
abbrev Shifts (b : σ →₀ ℕ) (N : ℕ) := (i : σ) → Fin (N - b i)

variable [Fintype σ] {N : ℕ} {b : σ →₀ ℕ}

def shift (a : Shifts b N) : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => (a i).val)

theorem shift_injective : Function.Injective (shift (b := b) (N := N)) := by
  intro a a' h
  funext i
  exact Fin.ext (DFunLike.congr_fun h i)

theorem shift_fits (a : Shifts b N) (i : σ) : (b + shift a) i < N := by
  change b i + (a i).val < N
  have := (a i).isLt
  omega

/-- The point indexed by `j` in the product of the coordinate grids `x i`. -/
def point (x : σ → Fin N → R) (j : σ → Fin N) : σ → R := fun i => x i (j i)

/-- Polynomial approximation to precision `D` times the maximal ideal,
with any one prescribed exponent retained. -/
def Approximates (x : σ → Fin N → R) (f : (σ →₀ ℕ) → R) (v : (σ → Fin N) → R) : Prop :=
  ∀ D : R, D ≠ 0 → ∀ e : σ →₀ ℕ, ∃ t : Finset (σ →₀ ℕ), e ∈ t ∧
    ∀ j, (∑ k ∈ t, f k * power (point x j) k) - v j ∈ Ideal.span {D} * maximalIdeal R

variable {x : σ → Fin N → R} {v : (σ → Fin N) → R} {f : (σ →₀ ℕ) → R}
    {m : MonomialOrder σ}

/-- A vanishing relation on the grid forces a residue convolution to vanish
at each exponent in the box, by clearing the interpolation denominator. -/
theorem relation_residue (hx : ∀ i, Function.Injective (x i))
    (hx₀ : ∀ i j, residue R (x i j) = 0) (hv : Approximates x f v)
    (r : Shifts b N → R)
    (hr : ∀ j, ∑ a, r a * (power (point x j) (shift a) * v j) = 0)
    (c : σ →₀ ℕ) (hc : ∀ i, c i < N) :
    ∃ t : Finset (σ →₀ ℕ), b ∈ t ∧
      ∑ a, residue R (r a) * (∑ e ∈ t, residue R (f e) *
        (if e + shift a = c then 1 else 0)) = 0 := by
  obtain ⟨D, w, u, hD, hw, hu⟩ := box_moments x hx hx₀ c hc
  obtain ⟨t, hbt, ht⟩ := hv D hD b
  let p := fun j => ∑ e ∈ t, f e * power (point x j) e
  have hmem : ∑ j, w j * (∑ a, r a * (power (point x j) (shift a) * p j)) ∈
      Ideal.span {D} * maximalIdeal R := by
    apply Ideal.sum_mem
    intro j _
    apply Ideal.mul_mem_left
    rw [← sub_zero (∑ a, r a * (power (point x j) (shift a) * p j)), ← hr j,
      ← sum_sub_distrib]
    apply Ideal.sum_mem
    intro a _
    rw [← mul_sub, ← mul_sub]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (ht j))
  have heq : ∑ j, w j * (∑ a, r a * (power (point x j) (shift a) * p j)) =
      D * ∑ a, r a * ∑ e ∈ t, f e * u (e + shift a) := by
    simp only [p, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun e _ => ?_
    rw [mul_left_comm D, mul_left_comm D, ← hw, mul_sum, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [power_add]
    unfold point
    ring
  rw [heq, Ideal.mem_span_singleton_mul] at hmem
  obtain ⟨z, hz, he⟩ := hmem
  have h := (residue_eq_zero_iff _).mpr hz
  rw [mul_left_cancel₀ hD he] at h
  exact ⟨t, hbt, by simpa only [map_sum, map_mul, hu] using h⟩

/-- At the least unit shift the convolution has a unique nonzero summand. -/
theorem initial_convolution (hf : Initial m f b) {r : Shifts b N → R}
    {a : Shifts b N} (ha : MinimalFor (fun i => residue R (r i) ≠ 0)
      (fun i => m.toSyn (shift i)) a) {t : Finset (σ →₀ ℕ)} (ht : b ∈ t) :
    ∑ i, residue R (r i) * (∑ e ∈ t, residue R (f e) *
      (if e + shift i = b + shift a then 1 else 0)) ≠ 0 := by
  rw [sum_eq_single_of_mem a (mem_univ a)]
  · apply mul_ne_zero ha.prop
    rw [sum_eq_single_of_mem b ht]
    · simpa using hf.prop
    · intro e _ he
      simp [he]
  · intro i _ hi
    by_cases hri : residue R (r i) = 0
    · rw [hri, zero_mul]
    have hlt : m.toSyn (shift a) < m.toSyn (shift i) :=
      lt_of_le_of_ne (ha.le hri) (fun h => hi (shift_injective (m.toSyn.injective h.symm)))
    apply (mul_eq_zero.mpr ∘ Or.inr)
    apply sum_eq_zero
    intro e _
    by_cases hfe : residue R (f e) = 0
    · rw [hfe, zero_mul]
    have hne : e + shift i ≠ b + shift a := by
      intro h
      have he := congrArg m.toSyn h
      rw [map_add, map_add] at he
      exact (add_lt_add_of_le_of_lt (hf.le hfe) hlt).ne he.symm
    simp [hne]

/-- Linear independence of all admissible monomial multiples, already
restricted to the nonzero evaluations. -/
theorem linearIndependent_shifts (hx : ∀ i, Function.Injective (x i))
    (hx₀ : ∀ i j, residue R (x i j) = 0) (hv : Approximates x f v)
    (hf : Initial m f b) :
    LinearIndependent R (fun a : Shifts b N => fun j : {j // v j ≠ 0} =>
      power (point x j.val) (shift a) * v j.val) := by
  rw [Fintype.linearIndependent_iff]
  intro r hr i
  by_contra hi
  obtain ⟨d, s, hd, hs, hs₀⟩ := remove_content r ⟨i, hi⟩
  have hrel (j) : ∑ a, s a * (power (point x j) (shift a) * v j) = 0 := by
    by_cases hj : v j = 0
    · simp [hj]
    have h := congrFun hr ⟨j, hj⟩
    apply mul_left_cancel₀ hd
    simpa only [sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hs, mul_sum, mul_assoc,
      mul_zero] using h
  obtain ⟨a, ha⟩ := exists_minimalFor_of_wellFoundedLT _ (fun i => m.toSyn (shift i)) hs₀
  obtain ⟨t, ht, ht₀⟩ := relation_residue hx hx₀ hv s hrel _ (shift_fits a)
  exact initial_convolution hf ha ht ht₀

/-- Sharp product lower bound in the whole box, valid also when the set
of shifts is empty. -/
theorem card_nonzero (hx : ∀ i, Function.Injective (x i))
    (hx₀ : ∀ i j, residue R (x i j) = 0) (hv : Approximates x f v)
    (hf : Initial m f b) :
    ∏ i, (N - b i) ≤ Fintype.card {j // v j ≠ 0} := by
  have h := (linearIndependent_shifts hx hx₀ hv hf).fintype_card_le_finrank
  simpa only [Module.finrank_pi, Shifts, Fintype.card_pi, Fintype.card_fin] using h

end TorsionFields.Rigidity.GridCount
