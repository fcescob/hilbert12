import Research.Geometry.VerticalBranch

/-! A single vertical specialization bounds the branch loci of all maps of
coprime degree. A second specialization handles the remaining primary part.
In particular there is no degree bound on the individual maps to be supplied. -/
noncomputable section
namespace TorsionFields.Geometry.VerticalBranch
open Finset
open scoped Classical
variable {X I : Type*}

/-- A set closed under inverse images except at `E` can have no more
weight than twice the weight of the exceptions. -/
theorem weight_bound (f : X → X) (w : X → ℕ) (T E : Finset X)
    (hex : ∀ y ∈ T, y ∉ E → 2 * w y ≤ ∑ x ∈ T with f x = y, w x) :
    ∑ y ∈ T, w y ≤ 2 * ∑ y ∈ E, w y := by
  have h : 2 * ∑ y ∈ T \ E, w y ≤ ∑ x ∈ T, w x := by
    rw [Finset.mul_sum]
    refine (sum_le_sum (fun y hy => hex y (mem_sdiff.mp hy).1 (mem_sdiff.mp hy).2)).trans ?_
    exact (sum_fiberwise_eq_sum_filter T (T \ E) f w).le.trans
      (sum_le_sum_of_subset (filter_subset _ _))
  have he : ∑ y ∈ T ∩ E, w y ≤ ∑ y ∈ E, w y := sum_le_sum_of_subset inter_subset_right
  have ht := sum_inter_add_sum_sdiff T E w
  omega

/-- The inverse-image hypothesis can be checked on each branch locus
separately, rather than on their potentially infinite union. -/
theorem finite_of_expansion (f : X → X) (w : X → ℕ) (E : Set X) (hE : E.Finite)
    (B : I → Set X) (hB : ∀ i, (B i).Finite) (hp : ∀ i, ∀ x ∈ B i, 0 < w x)
    (hpre : ∀ i, f ⁻¹' (B i \ E) ⊆ B i)
    (hex : ∀ i, ∀ y ∈ B i, y ∉ E → ∀ T : Finset X, f ⁻¹' {y} ⊆ T →
      2 * w y ≤ ∑ x ∈ T with f x = y, w x) :
    (⋃ i, B i).Finite := by
  by_contra hinf
  let N := 2 * ∑ x ∈ hE.toFinset, w x
  obtain ⟨s,hs,hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (N+1)
  obtain ⟨D,hD,hsD⟩ := Set.finite_subset_iUnion s.finite_toSet hs
  have ht : (⋃ i ∈ D, B i).Finite := hD.biUnion fun i _ => hB i
  let T := ht.toFinset
  have hle : s.card ≤ ∑ x ∈ T, w x := by
    rw [card_eq_sum_ones]
    refine (sum_le_sum (fun x hx => ?_)).trans (sum_le_sum_of_subset ?_)
    · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hs hx)
      exact hp i x hi
    · intro x hx
      exact ht.mem_toFinset.mpr (hsD hx)
  rw [hcard] at hle
  refine Nat.not_succ_le_self N (hle.trans (weight_bound f w T hE.toFinset ?_))
  intro y hy he
  obtain ⟨i,hi,hy⟩ := Set.mem_iUnion₂.mp (ht.mem_toFinset.mp hy)
  have hye : y ∉ E := fun h => he (hE.mem_toFinset.mpr h)
  apply hex i y hy hye
  intro x hx
  apply ht.mem_toFinset.mpr
  apply Set.mem_iUnion₂.mpr
  refine ⟨i,hi,hpre i ?_⟩
  change f x ∈ B i \ E
  rw [show f x = y from hx]
  exact ⟨hy,hye⟩

/-- Split each word into its p-primary and prime-to-p parts. Fix finitely
many witnesses for all branch values of the latter. One fresh auxiliary
prime then controls all the former parts applied to all those witnesses. -/
theorem finite_of_coprime [Monoid I] (δ : I →* ℕ) (u : I → X → X) (B : I → Set X)
    (hpos : ∀ i, 0 < δ i)
    (hmul : ∀ a b, B (a*b) = B a ∪ u a '' B b)
    (hsplit : ∀ (i : I) (p : ℕ), p.Prime → ∃ a b : I,
      i = a*b ∧ (∃ n : ℕ, δ a ∣ p^n) ∧ (δ b).Coprime p)
    (hgood : ∀ N : ℕ, 0 < N → ∃ p : ℕ, p.Prime ∧ p.Coprime N ∧
      (⋃ i : {i : I // (δ i).Coprime p}, B i.val).Finite) :
    (⋃ i, B i).Finite := by
  obtain ⟨p,hp,_,h⟩ := hgood 1 one_pos
  let J := {i : I // (δ i).Coprime p}
  obtain ⟨D,hD,hsub⟩ := Set.finite_subset_iUnion h (Set.Subset.refl _)
  let N := p * ∏ i ∈ hD.toFinset, δ i.val
  have hn : 0 < N := Nat.mul_pos hp.pos (prod_pos fun i _ => hpos i.val)
  obtain ⟨q,_,hq,h'⟩ := hgood N hn
  have hqp : q.Coprime p := hq.of_dvd_right (dvd_mul_right _ _)
  apply h'.subset
  intro x hx
  obtain ⟨i,hx⟩ := Set.mem_iUnion.mp hx
  obtain ⟨a,b,rfl,⟨n,ha⟩,hb⟩ := hsplit i p hp
  have hqa := (hqp.pow_right n).of_dvd_right ha
  rw [hmul] at hx
  rcases hx with hx | ⟨y,hy,rfl⟩
  · exact Set.mem_iUnion.mpr ⟨⟨a,hqa.symm⟩,hx⟩
  obtain ⟨j,hj,hy⟩ := Set.mem_iUnion₂.mp (hsub (Set.mem_iUnion.mpr ⟨(⟨b,hb⟩ : J),hy⟩))
  have hqj : q.Coprime (δ j.val) := hq.of_dvd_right
    (dvd_mul_of_dvd_right (dvd_prod_of_mem _ (hD.mem_toFinset.mpr hj)) p)
  have hqa' : (δ (a*j.val)).Coprime q := by rw [map_mul]; exact (hqa.mul_right hqj).symm
  exact Set.mem_iUnion.mpr ⟨⟨a*j.val,hqa'⟩, (hmul _ _).symm ▸ Or.inr ⟨y,hy,rfl⟩⟩

#print axioms weight_bound
#print axioms finite_of_expansion
#print axioms finite_of_coprime
end TorsionFields.Geometry.VerticalBranch
