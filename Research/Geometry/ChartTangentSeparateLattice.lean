import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Noetherian.Defs

/-! Simultaneous eigenlattices over a local domain with principal maximal
ideal. Separation is only required between distinct joint characters. A
nonprimitive determinant yields a residual relation supported on a single
joint character, so one column can be improved in its original slot. -/
noncomputable section
namespace TorsionFields.Geometry.ChartTangent
open Matrix IsLocalRing
open scoped Classical

variable {I J R : Type} [Fintype J] [DecidableEq J] [CommRing R]

lemma eigenColumns_iff (M A : Matrix J J R) (d : J → R) :
    M * A = A * diagonal d ↔ ∀ j, M *ᵥ A.col j = d j • A.col j := by
  constructor
  · intro h j
    funext k
    have he := congrArg (fun N : Matrix J J R => N k j) h
    rw [mul_diagonal, mul_comm] at he
    exact he
  · intro h
    ext k j
    rw [mul_diagonal, mul_comm]
    exact congrFun (h j) k

omit [Fintype J] in
lemma map_diagonal {S : Type} [CommRing S] (f : R →+* S) (d : J → R) :
    (diagonal d).map f = diagonal (f ∘ d) := by
  ext j k
  simp [diagonal_apply, apply_ite f]

variable [IsLocalRing R] (M : I → Matrix J J R) (d : I → J → R)
  (hsep : ∀ j k, (∀ i, d i j = d i k) ∨ ∃ i, IsUnit (d i j - d i k))
  {A : Matrix J J R} (ha : ∀ i, M i * A = A * diagonal (d i))

local notation "k₀" => ResidueField R
local notation "ρ" => residue R

include hsep ha in
/-- Filter a residual relation by successive differences of diagonal
operators. No separating single operator or finite operator family is needed. -/
private lemma residual_relation {x : J → k₀} (hx : A.map ρ *ᵥ x = 0)
    {j : J} (hj : x j ≠ 0) :
    ∃ y : J → k₀, y j = 1 ∧ A.map ρ *ᵥ y = 0 ∧ ∀ k, y k ≠ 0 → ∀ i, d i j = d i k := by
  have stable (i : I) (y : J → k₀) (hy : A.map ρ *ᵥ y = 0) :
      A.map ρ *ᵥ (diagonal (ρ ∘ d i) *ᵥ y) = 0 := by
    have h := congrArg (fun N : Matrix J J R => N.map ρ) (ha i)
    rw [Matrix.map_mul, Matrix.map_mul, map_diagonal] at h
    rw [mulVec_mulVec, ← h, ← mulVec_mulVec, hy, mulVec_zero]
  have cut (s : Finset J) : ∃ y : J → k₀, y j ≠ 0 ∧ A.map ρ *ᵥ y = 0 ∧
      ∀ k ∈ s, y k ≠ 0 → ∀ i, d i j = d i k := by
    induction s using Finset.induction_on with
    | empty => exact ⟨x, hj, hx, by simp⟩
    | @insert k s _ ih =>
      obtain ⟨y, hj', hy, hys⟩ := ih
      rcases hsep j k with he | ⟨i, hi⟩
      · refine ⟨y, hj', hy, ?_⟩
        intro l hl hn
        rcases Finset.mem_insert.mp hl with rfl | hl
        · exact he
        · exact hys l hl hn
      · let z := diagonal (ρ ∘ d i) *ᵥ y - ρ (d i k) • y
        have hz (l) : z l = ρ (d i l - d i k) * y l := by
          simp [z, mulVec_diagonal, sub_mul]
        refine ⟨z, ?_, ?_, ?_⟩
        · rw [hz]
          exact mul_ne_zero ((residue_ne_zero_iff_isUnit _).mpr hi) hj'
        · rw [show z = _ - _ from rfl, mulVec_sub, stable i y hy, mulVec_smul, hy, smul_zero,
            sub_zero]
        · intro l hl hn
          rw [hz] at hn
          rcases Finset.mem_insert.mp hl with rfl | hl
          · simp at hn
          · exact hys l hl (right_ne_zero_of_mul hn)
  obtain ⟨y, hj', hy, hys⟩ := cut Finset.univ
  refine ⟨(y j)⁻¹ • y, by simp [hj'], by rw [mulVec_smul, hy, smul_zero], ?_⟩
  intro k hk
  exact hys k (Finset.mem_univ _) (right_ne_zero_of_mul hk)

include hsep ha in
private lemma lift_relation (hn : ¬ IsUnit A.det) :
    ∃ (j : J) (c : J → R), c j = 1 ∧ (∀ k, c k ≠ 0 → ∀ i, d i j = d i k) ∧
      ∀ k, (A *ᵥ c) k ∈ maximalIdeal R := by
  have hz : (A.map ρ).det = 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, ← not_ne_iff, residue_ne_zero_iff_isUnit]
    exact hn
  obtain ⟨x, hx, hx'⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
  obtain ⟨y, hj', hy, hs⟩ := residual_relation M d hsep ha hx' (j := j) hj
  choose b hb using fun k => residue_surjective (R := R) (y k)
  let c (k : J) := if k = j then (1 : R) else if y k = 0 then 0 else b k
  have hc : ρ ∘ c = y := by
    funext k
    by_cases h : k = j
    · subst k; simp [c, hj']
    by_cases hk : y k = 0 <;> simp [c, h, hk, hb]
  refine ⟨j, c, by simp [c], ?_, ?_⟩
  · intro k hk
    apply hs k
    intro h
    by_cases hkj : k = j
    · subst k; exact one_ne_zero (hj'.symm.trans h)
    exact hk (by simp [c, hkj, h])
  · intro k
    rw [← residue_eq_zero_iff, RingHom.map_mulVec, hc, hy]
    rfl

variable [IsDomain R]

omit [IsLocalRing R] in
/-- A divisible column combination supported on equal characters can be
divided without disturbing any of the eigenvalue labels. -/
private lemma replace_column {π : R} (hπ : π ≠ 0) (j : J) (c w : J → R)
    (hc : ∀ k, c k ≠ 0 → ∀ i, d i j = d i k) (hw : A *ᵥ c = π • w)
    (ha : ∀ i, M i * A = A * diagonal (d i)) :
    ∀ i, M i * A.updateCol j w = A.updateCol j w * diagonal (d i) := by
  intro i
  have hd : diagonal (d i) *ᵥ c = d i j • c := by
    funext k
    rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases hk : c k = 0
    · simp [hk]
    rw [hc k hk i]
  rw [eigenColumns_iff]
  intro l
  by_cases h : l = j
  · subst l
    rw [show (A.updateCol j w).col j = w from funext fun _ => updateCol_self]
    apply smul_right_injective (J → R) hπ
    dsimp only
    rw [← mulVec_smul, ← hw, mulVec_mulVec, ha, ← mulVec_mulVec, hd, mulVec_smul, hw,
      smul_comm]
  · rw [show (A.updateCol j w).col l = A.col l from funext fun _ => updateCol_ne h]
    exact (eigenColumns_iff _ _ _).mp (ha i) l

include hsep ha in
private theorem improve {π : R} (hp : maximalIdeal R = Ideal.span {π}) (hπ : π ≠ 0)
    (hd : A.det ≠ 0) (hn : ¬ IsUnit A.det) :
    ∃ B : Matrix J J R, B.det ≠ 0 ∧ (∀ i, M i * B = B * diagonal (d i)) ∧
      Ideal.span {A.det} < Ideal.span {B.det} := by
  obtain ⟨j, c, hj, hc, hm⟩ := lift_relation M d hsep ha hn
  have hv (k) : π ∣ (A *ᵥ c) k := Ideal.mem_span_singleton.mp (hp ▸ hm k)
  choose w hw using hv
  have he : A *ᵥ c = π • w := funext hw
  have hdet : A.det = π * (A.updateCol j w).det := by
    have hs : (fun k => ∑ i, c i • A k i) = A *ᵥ c := by
      funext k
      simp only [mulVec_apply, dotProduct, row_apply, smul_eq_mul, mul_comm]
    have h := A.det_updateCol_sum j c
    rw [hs, he, det_updateCol_smul, hj, one_smul] at h
    exact h.symm
  have hb : (A.updateCol j w).det ≠ 0 := right_ne_zero_of_mul (hdet ▸ hd)
  refine ⟨_, hb, replace_column M d hπ j c w hc he ha,
    Ideal.span_singleton_lt_span_singleton.mpr ⟨hb, π, ?_, hdet.trans (mul_comm _ _)⟩⟩
  rw [← mem_nonunits_iff, ← mem_maximalIdeal, hp]
  exact Ideal.subset_span rfl

include hsep in
/-- Saturate an integral independent simultaneous eigenfamily to a basis.
Only residual separation of distinct joint characters is used. -/
theorem saturated_basis [IsNoetherianRing R] {π : R}
    (hp : maximalIdeal R = Ideal.span {π}) (hπ : π ≠ 0)
    (A : Matrix J J R) (hd : A.det ≠ 0) (ha : ∀ i, M i * A = A * diagonal (d i)) :
    ∃ U : (Matrix J J R)ˣ, ∀ i, U⁻¹.val * M i * U.val = diagonal (d i) := by
  let S : Set (Ideal R) := {L | ∃ B : Matrix J J R, B.det ≠ 0 ∧
    (∀ i, M i * B = B * diagonal (d i)) ∧ Ideal.span {B.det} = L}
  obtain ⟨_, ⟨B, hb, he, rfl⟩, hmax⟩ := set_has_maximal_iff_noetherian.mpr
    (inferInstance : IsNoetherian R R) S ⟨_, A, hd, ha, rfl⟩
  have hu : IsUnit B := by
    rw [isUnit_iff_isUnit_det]
    by_contra hn
    obtain ⟨B', hb', he', hlt⟩ := improve M d hsep he hp hπ hb hn
    exact hmax _ ⟨B', hb', he', rfl⟩ hlt
  refine ⟨hu.unit, fun i => ?_⟩
  have hi : M i * hu.unit.val = hu.unit.val * diagonal (d i) := he i
  rw [mul_assoc, hi, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

#print axioms saturated_basis
end TorsionFields.Geometry.ChartTangent
