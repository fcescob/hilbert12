/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.NumberTheory.NumberField.TotallyPositive. -/
module

public import Mathlib
public import TauCeti.Algebra.Order.Ring.Units
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Trace

public section

open NumberField InfinitePlace

namespace NumberField

variable {K : Type*} [Field K]

/-- An element of a number field is **totally positive** when it is strictly positive under every
real embedding `K →+* ℝ` (equivalently, at every real infinite place `w`). For a totally complex
field the condition is vacuous; the content is at the real places. -/
def IsTotallyPositive (x : K) : Prop :=
  ∀ (w : InfinitePlace K) (hw : w.IsReal), 0 < embedding_of_isReal hw x

/-- Introduction and elimination form of `IsTotallyPositive`: total positivity is exactly strict
positivity at every real infinite place. -/
@[simp, grind =] theorem isTotallyPositive_iff {x : K} :
    IsTotallyPositive x ↔ ∀ (w : InfinitePlace K) (hw : w.IsReal), 0 < embedding_of_isReal hw x :=
  Iff.rfl

/-- Every nonzero square is totally positive: at each real place its value is the square of a
nonzero real. -/
theorem isTotallyPositive_sq {x : K} (hx : x ≠ 0) : IsTotallyPositive (x ^ 2) :=
  isTotallyPositive_iff.mpr fun w hw => by
    rw [map_pow]; exact sq_pos_iff.mpr ((map_ne_zero _).mpr hx)

/-- The subgroup of **totally positive units** of `Kˣ`: the intersection, over the real infinite
places `w`, of the preimages of the positive units of `ℝ` under the real embedding `w`. It is the
kernel of the sign (signature) map on units, and controls the comparison between the narrow class
group `Cl⁺(K)` and the ordinary class group `Cl(K)`. -/
noncomputable def totallyPositiveUnits : Subgroup Kˣ :=
  ⨅ (w : InfinitePlace K) (hw : w.IsReal),
    (Units.posSubgroup ℝ).comap (Units.map (embedding_of_isReal hw).toMonoidHom)

/-- A unit lies in `totallyPositiveUnits` exactly when its underlying field element is totally
positive. -/
@[simp]
theorem mem_totallyPositiveUnits {u : Kˣ} :
    u ∈ totallyPositiveUnits ↔ IsTotallyPositive (u : K) := by
  simp only [totallyPositiveUnits, Subgroup.mem_iInf, Subgroup.mem_comap,
    Units.mem_posSubgroup, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
    isTotallyPositive_iff]

variable [NumberField K]

/-- **Every residue class modulo a nonzero ideal contains a nonzero totally positive integer.**
Adding a large enough multiple of the square of a nonzero element of `H` makes every real embedding
of `a` positive without moving `a` out of its class modulo `H`.

This is the archimedean adjustment behind any construction that has to reconcile an ideal-theoretic
congruence with the real places, such as choosing a coprime representative of a narrow ideal class
or a generator congruent to one modulo a ray-class modulus. -/
theorem exists_isTotallyPositive_sub_mem {H : Ideal (𝓞 K)} (hH : H ≠ ⊥) (a : 𝓞 K) :
    ∃ b : 𝓞 K, b ≠ 0 ∧ b - a ∈ H ∧ IsTotallyPositive (b : K) := by
  classical
  obtain ⟨q, hqH, hq0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hH
  -- The square of a nonzero element of `H` lies in `H` and is totally positive.
  have hpH : q ^ 2 ∈ H := by rw [sq]; exact Ideal.mul_mem_left H q hqH
  have hppos : IsTotallyPositive ((q ^ 2 : 𝓞 K) : K) := by
    simpa only [map_pow] using
      isTotallyPositive_sq (K := K) (RingOfIntegers.coe_ne_zero_iff.mpr hq0)
  set B : ℝ := ∑ w : {w : InfinitePlace K // w.IsReal},
    |embedding_of_isReal w.property (a : K)| / embedding_of_isReal w.property
        ((q ^ 2 : 𝓞 K) : K) with hB
  -- Any natural number exceeding `B` clears the negative values of `a` at every real place.
  have key : ∀ m : ℕ, B < m → IsTotallyPositive ((a + (m : 𝓞 K) * q ^ 2 : 𝓞 K) : K) := by
    intro m hm w hw
    have hpw : 0 < embedding_of_isReal hw ((q ^ 2 : 𝓞 K) : K) := hppos w hw
    have hle : |embedding_of_isReal hw (a : K)| /
        embedding_of_isReal hw ((q ^ 2 : 𝓞 K) : K) ≤ B := by
      rw [hB]
      exact Finset.single_le_sum (f := fun v : {w : InfinitePlace K // w.IsReal} =>
          |embedding_of_isReal v.property (a : K)| / embedding_of_isReal v.property
              ((q ^ 2 : 𝓞 K) : K))
        (fun v _ => div_nonneg (abs_nonneg _) (hppos v.val v.property).le)
        (a := (⟨w, hw⟩ : {w : InfinitePlace K // w.IsReal})) (Finset.mem_univ _)
    have hlt : |embedding_of_isReal hw (a : K)| <
        m * embedding_of_isReal hw ((q ^ 2 : 𝓞 K) : K) :=
      (div_lt_iff₀ hpw).mp (hle.trans_lt hm)
    have hval : embedding_of_isReal hw ((a + (m : 𝓞 K) * q ^ 2 : 𝓞 K) : K) =
        embedding_of_isReal hw (a : K) + m * embedding_of_isReal hw ((q ^ 2 : 𝓞 K) : K) := by
      push_cast
      simp
    rw [hval]
    have := neg_abs_le (embedding_of_isReal hw (a : K))
    linarith
  obtain ⟨n, hn⟩ := exists_nat_gt B
  -- One of two consecutive shifts is nonzero, and both are large enough.
  set m : ℕ := if a + (n : 𝓞 K) * q ^ 2 = 0 then n + 1 else n with hm
  have hmB : B < m := by
    rw [hm]
    split_ifs with h
    · exact hn.trans (by push_cast; linarith)
    · exact hn
  refine ⟨a + (m : 𝓞 K) * q ^ 2, ?_, by simpa using H.mul_mem_left _ hpH, key m hmB⟩
  rw [hm]
  split_ifs with h
  · have hshift : a + ((n + 1 : ℕ) : 𝓞 K) * q ^ 2 =
        (a + (n : 𝓞 K) * q ^ 2) + q ^ 2 := by
      push_cast
      ring
    rw [hshift, h, zero_add]
    exact pow_ne_zero 2 hq0
  · exact h

/-- `totallyPositiveUnits` has **finite index** in `Kˣ`: it is a finite intersection, over the real
infinite places, of the finite-index preimages of the positive units of `ℝ` (via the general
`Units.instFiniteIndexPosSubgroup` and `Subgroup.instFiniteIndexComap`). -/
instance finiteIndex_totallyPositiveUnits : (totallyPositiveUnits (K := K)).FiniteIndex := by
  rw [totallyPositiveUnits, iInf_subtype']
  exact Subgroup.finiteIndex_iInf fun _ => inferInstance

end NumberField
