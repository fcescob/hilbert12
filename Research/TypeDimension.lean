import Research.TypesLattice
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.GroupAction.Basic

/-! Recovering exact row multiplicities from the split-prime intersection counts,
and counting the dimensions consumed by distinct type orbits. -/

noncomputable section
namespace TorsionFields.Rigidity.CM
open scoped Classical Pointwise
open Finset MulAction

variable {Ω J K : Type*} [Fintype J] [Fintype K]

/-- Repeated supports are counted once for each row, not just once. -/
def rowMultiplicity (B : J → Set Ω) (T : Set Ω) : ℕ := #{j | B j = T}

private theorem sum_rowMultiplicity (B : J → Set Ω) (S : Finset (Set Ω)) :
    ∑ T ∈ S, rowMultiplicity B T = #{j | B j ∈ S} :=
  sum_card_fiberwise_eq_card_filter univ S B

/-- Invert the upper-set counts by descending induction. For the multiplicity
at `T`, the counts at supersets of `T` suffice, even for different row families. -/
theorem rowMultiplicity_eq_of_counts [Fintype Ω] {B : J → Set Ω} {C : K → Set Ω} {T : Set Ω}
    (h : ∀ A : Set Ω, T ⊆ A → #{j | A ⊆ B j} = #{k | A ⊆ C k}) :
    rowMultiplicity B T = rowMultiplicity C T := by
  induction T using WellFoundedGT.induction with
  | ind T ih =>
    let S := univ.filter (fun A : Set Ω => T ⊆ A)
    have hT : T ∈ S := mem_filter.mpr ⟨mem_univ _, Set.Subset.rfl⟩
    have total : ∑ A ∈ S, rowMultiplicity B A = ∑ A ∈ S, rowMultiplicity C A := by
      rw [sum_rowMultiplicity, sum_rowMultiplicity]
      simpa only [S, mem_filter, mem_univ, true_and] using h T Set.Subset.rfl
    have rest : ∑ A ∈ S.erase T, rowMultiplicity B A = ∑ A ∈ S.erase T, rowMultiplicity C A := by
      refine sum_congr rfl fun A hA => ?_
      obtain ⟨hne, hmem⟩ := mem_erase.mp hA
      have hsub := (mem_filter.mp hmem).2
      exact ih A (lt_of_le_of_ne hsub hne.symm) fun U hU => h U (hsub.trans hU)
    rw [← add_sum_erase _ _ hT, ← add_sum_erase S (rowMultiplicity C) hT, rest] at total
    exact add_right_cancel total

variable {G Δ : Type*} [Group G] [MulAction G Ω]

/-- A common count for every admissible lift. Membership of `g • e` already
ensures that `A` is nonempty. No invariance or orbit bound is postulated. -/
structure GridCounts (G : Type*) [Group G] [MulAction G Ω]
    (e : Ω) (B : J → Set Ω) (r : Set Ω → ℕ) : Prop where
  base : ∀ j, e ∈ B j
  compare : ∀ (g : G) (A : Set Ω), g • e ∈ A → r A = #{j | A ⊆ g • B j}

variable {e : Ω} {B : J → Set Ω} {r : Set Ω → ℕ} {T : Set Ω}

/-- Translate the lift at the same time as the intersection. -/
theorem GridCounts.count_smul (hr : GridCounts G e B r) (g : G) {h : G} {A : Set Ω}
    (hA : h • e ∈ A) : r (g • A) = r A := by
  have hmem : (g * h) • e ∈ g • A := by rwa [mul_smul, Set.smul_mem_smul_set_iff]
  rw [hr.compare _ _ hmem, hr.compare _ _ hA]
  simp only [mul_smul, Set.smul_set_subset_smul_set_iff]

/-- The orbit is closed under complementation as soon as one conjugation
exchanges the two halves. It need not commute with the whole action on `Ω`. -/
theorem IsHalf.compl_mem_orbit {c : G} (hc : IsHalf (c • ·) T) : Tᶜ ∈ orbit G T := by
  refine ⟨c⁻¹, ?_⟩
  ext x
  rw [Set.mem_inv_smul_set_iff]
  exact hc x

/-- Restriction of embeddings is surjective and equivariant, so pulling back
a type preserves its full orbit size. -/
theorem orbit_ncard_preimage [MulAction G Δ] {π : Ω → Δ} (hs : Function.Surjective π)
    (hp : ∀ (g : G) x, π (g • x) = g • π x) (Φ : Set Δ) :
    (orbit G (π ⁻¹' Φ)).ncard = (orbit G Φ).ncard := by
  have h (g : G) : g • (π ⁻¹' Φ) = π ⁻¹' (g • Φ) := by
    ext x
    simp only [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_preimage, hp]
  have he : orbit G (π ⁻¹' Φ) = Set.preimage π '' orbit G Φ := by
    ext S
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨g • Φ, ⟨g, rfl⟩, (h g).symm⟩
    · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
      exact ⟨g, h g⟩
  rw [he, Set.ncard_image_of_injective _ hs.preimage_injective]

variable [Fintype Ω]

/-- Both the point of `T` and the lift taking the base point to it may vary. -/
theorem GridCounts.lift_multiplicity_eq (hr : GridCounts G e B r) {g h : G}
    (hg : g • e ∈ T) (hh : h • e ∈ T) :
    rowMultiplicity (fun j => g • B j) T = rowMultiplicity (fun j => h • B j) T := by
  apply rowMultiplicity_eq_of_counts
  exact fun A hA => (hr.compare g A (hA hg)).symm.trans (hr.compare h A (hA hh))

/-- Across translated supports, any admissible lifts give the same multiplicity. -/
theorem GridCounts.orbit_multiplicity_eq (hr : GridCounts G e B r) (k : G) {g h : G}
    (hg : g • e ∈ T) (hh : h • e ∈ k • T) :
    rowMultiplicity (fun j => h • B j) (k • T) = rowMultiplicity (fun j => g • B j) T := by
  have hkg : (k * g) • e ∈ k • T := by rwa [mul_smul, Set.smul_mem_smul_set_iff]
  simpa only [rowMultiplicity, mul_smul, smul_left_cancel_iff] using
    hr.lift_multiplicity_eq hh hkg

/-- On the part of an orbit containing the base point these are the original
row multiplicities, with no translation of the family. -/
theorem GridCounts.rowMultiplicity_eq (hr : GridCounts G e B r) {A : Set Ω}
    (hA : A ∈ orbit G T) (heA : e ∈ A) (heT : e ∈ T) :
    rowMultiplicity B A = rowMultiplicity B T := by
  obtain ⟨k, rfl⟩ := hA
  simpa only [one_smul] using hr.orbit_multiplicity_eq k (g := 1) (h := 1)
    (T := T) (by rwa [one_smul]) (by rwa [one_smul])

/-- Complementation pairs the two parts of the orbit exactly. -/
theorem orbit_ncard_eq_twice (e : Ω) (hc : Tᶜ ∈ orbit G T) :
    (orbit G T).ncard = 2 * #{A ∈ (orbit G T).toFinset | e ∈ A} := by
  let O := (orbit G T).toFinset
  have closed (A : Set Ω) (hA : A ∈ O) : Aᶜ ∈ O := by
    obtain ⟨g, rfl⟩ := Set.mem_toFinset.mp hA
    apply Set.mem_toFinset.mpr
    rw [← Set.smul_set_compl]
    exact mem_orbit_of_mem_orbit g hc
  have pair : #{A ∈ O | e ∈ A} = #{A ∈ O | e ∉ A} := by
    refine card_bij' (fun A _ => Aᶜ) (fun A _ => Aᶜ) ?_ ?_ (fun _ _ => compl_compl _)
      (fun _ _ => compl_compl _)
    · intro A hA
      obtain ⟨hO, he⟩ := mem_filter.mp hA
      exact mem_filter.mpr ⟨closed A hO, not_not.mpr he⟩
    · intro A hA
      obtain ⟨hO, he⟩ := mem_filter.mp hA
      exact mem_filter.mpr ⟨closed A hO, he⟩
  have partition := card_filter_add_card_filter_not (s := O) (fun A => e ∈ A)
  rw [← pair, ← two_mul] at partition
  exact (Set.ncard_eq_toFinset_card' _).trans partition.symm

/-- Exact cost of one orbit, including repeated rows. -/
theorem GridCounts.orbit_weight (hr : GridCounts G e B r) (j : J)
    (hc : (B j)ᶜ ∈ orbit G (B j)) :
    (orbit G (B j)).ncard * rowMultiplicity B (B j) = 2 * #{k | B k ∈ orbit G (B j)} := by
  let S := (orbit G (B j)).toFinset.filter (fun A => e ∈ A)
  have cost : ∑ A ∈ S, rowMultiplicity B A = #S * rowMultiplicity B (B j) := by
    apply sum_const_nat
    intro A hA
    obtain ⟨hO, he⟩ := mem_filter.mp hA
    exact hr.rowMultiplicity_eq (Set.mem_toFinset.mp hO) he (hr.base j)
  rw [orbit_ncard_eq_twice e hc, Nat.mul_assoc, ← cost, sum_rowMultiplicity]
  simp only [S, mem_filter, Set.mem_toFinset, hr.base, and_true]

/-- Additive bound for any family of row representatives of distinct type
orbits. Norm rows and unselected orbits consume the unused dimension. -/
theorem GridCounts.sum_orbit_weights_le (hr : GridCounts G e B r) (R : Finset J)
    (hrep : Set.InjOn (fun j => orbit G (B j)) R)
    (hc : ∀ j ∈ R, (B j)ᶜ ∈ orbit G (B j)) :
    ∑ j ∈ R, (orbit G (B j)).ncard * rowMultiplicity B (B j) ≤ 2 * Fintype.card J := by
  let f := fun j => orbit G (B j)
  calc
    _ = ∑ j ∈ R, 2 * #{k | f k = f j} := by
      refine sum_congr rfl fun j hj => ?_
      rw [hr.orbit_weight j (hc j hj)]
      simp only [f, orbit_eq_iff]
    _ = 2 * ∑ O ∈ R.image f, #{k | f k = O} := by rw [← mul_sum, sum_image hrep]
    _ ≤ _ := by
      rw [sum_card_fiberwise_eq_card_filter]
      exact Nat.mul_le_mul_left 2 (card_le_univ _)

theorem GridCounts.sum_orbit_ncard_le (hr : GridCounts G e B r) (R : Finset J)
    (hrep : Set.InjOn (fun j => orbit G (B j)) R)
    (hc : ∀ j ∈ R, (B j)ᶜ ∈ orbit G (B j)) :
    ∑ j ∈ R, (orbit G (B j)).ncard ≤ 2 * Fintype.card J := by
  refine le_trans (sum_le_sum fun j _ => ?_) (hr.sum_orbit_weights_le R hrep hc)
  exact Nat.le_mul_of_pos_right _ (card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩)

/-- The full orbit, not just its base-point-containing part, has size at most
twice the row count. The complement condition is needed only at the given row. -/
theorem GridCounts.orbit_ncard_le (hr : GridCounts G e B r) (j : J) {c : G}
    (hc : IsHalf (c • ·) (B j)) : (orbit G (B j)).ncard ≤ 2 * Fintype.card J := by
  simpa using hr.sum_orbit_ncard_le {j} (by rw [coe_singleton]; exact Set.injOn_singleton _ _) (by
    intro k hk
    obtain rfl := mem_singleton.mp hk
    exact hc.compl_mem_orbit)

/-- The dimension estimate on the type downstairs, before restriction pullback. -/
theorem GridCounts.type_orbit_ncard_le [MulAction G Δ] (hr : GridCounts G e B r)
    {π : Ω → Δ} (hs : Function.Surjective π) (hp : ∀ (g : G) x, π (g • x) = g • π x)
    {Φ : Set Δ} {c : G} (hc : IsHalf (c • ·) Φ) (j : J) (hj : B j = π ⁻¹' Φ) :
    (orbit G Φ).ncard ≤ 2 * Fintype.card J := by
  rw [← orbit_ncard_preimage hs hp, ← hj]
  apply hr.orbit_ncard_le j (c := c)
  rw [hj]
  intro x
  simpa only [Set.mem_preimage, hp] using hc (π x)

end TorsionFields.Rigidity.CM
