import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace TorsionFields.Geometry.RankTest

variable {R α β : Type*} [CommRing R] [Fintype α] [DecidableEq α] [Fintype β]

/-- If the rows of `A` modulo `P` are combinations of `#β` fixed rows, every
nonzero term of the multilinear expansion uses at least `#α - #β` error rows. -/
theorem pow_dvd_det_of_rows (A : Matrix α α R) (P : R) (c : α → β → R) (V : β → α → R)
    (h : ∀ i j, P ∣ A i j - ∑ b, c i b * V b j) :
    P ^ (Fintype.card α - Fintype.card β) ∣ A.det := by
  classical
  choose E hE using h
  let C (i : α) (b : Option β) := b.elim P (c i)
  let W (i : α) (b : Option β) := b.elim (E i) V
  have hrows : (fun i => A i) = fun i => ∑ b, C i b • W i b := by
    funext i j
    rw [Fintype.sum_option, Pi.add_apply, Finset.sum_apply]
    exact sub_eq_iff_eq_add.mp (hE i j)
  let D := (Matrix.detRowAlternating (n := α) (R := R)).toMultilinearMap
  change P ^ (Fintype.card α - Fintype.card β) ∣ D (fun i => A i)
  rw [hrows, D.map_sum (fun i (b : Option β) => C i b • W i b)]
  apply Finset.dvd_sum
  intro σ _
  rw [D.map_smul_univ (fun i => C i (σ i)) (fun i => W i (σ i)), smul_eq_mul]
  by_cases hinj : Function.Injective (fun i => W i (σ i))
  · let pick : {i // σ i ≠ none} → β := fun i =>
      (σ i.val).get (Option.isSome_iff_ne_none.mpr i.property)
    have hpick : Function.Injective pick := by
      intro i j hij
      have he : σ i.val = σ j.val := Option.get_inj.mp hij
      apply Subtype.ext
      apply hinj
      change W i.val (σ i.val) = W j.val (σ j.val)
      rw [he]
      obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp j.property
      rw [hb]
      rfl
    have hc := Fintype.card_le_of_injective pick hpick
    rw [Fintype.card_subtype] at hc
    let s := Finset.univ.filter (fun i => σ i = none)
    have hs : Fintype.card α - Fintype.card β ≤ s.card := by
      apply Nat.sub_le_iff_le_add.mpr
      exact (Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (fun i => σ i = none)).symm.le.trans (Nat.add_le_add_left hc _)
    apply dvd_mul_of_dvd_left
    refine (pow_dvd_pow P hs).trans ?_
    rw [← Finset.prod_const]
    refine dvd_trans ?_ (Finset.prod_dvd_prod_of_subset s Finset.univ
      (fun i => C i (σ i)) (Finset.subset_univ s))
    apply Finset.prod_dvd_prod_of_dvd
    intro i hi
    rw [(Finset.mem_filter.mp hi).2]
    exact dvd_refl P
  · have hz : D (fun i => W i (σ i)) = 0 :=
      Matrix.detRowAlternating.map_eq_zero_of_not_injective _ hinj
    rw [hz, mul_zero]
    exact dvd_zero _

#print axioms pow_dvd_det_of_rows

end TorsionFields.Geometry.RankTest
