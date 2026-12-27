import Research.Frequencies

noncomputable section
namespace TorsionFields.RayWave.Code
open scoped Classical Packet
open Finset Filter Topology
variable (C : Code)

/-- Only primes at most `N` can affect the count on `(0,N]`. -/
lemma proportion_exceptional_le (hs : C.Sparse) (k N : ℕ) :
    proportion (C.exceptional k) N ≤ C.tailMass k := by
  let s := (Iic N).preimage (fun i => C.prime (i + k))
    (C.distinct.comp (add_left_injective k)).injOn
  let multiples (i : ℕ) := (Ioc 0 N).filter (C.prime (i + k) ∣ ·)
  have hsub : (Ioc 0 N).filter (C.exceptional k) ⊆ s.biUnion multiples := by
    intro n hn
    obtain ⟨hn, i, hi, hd⟩ := mem_filter.mp hn
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
    refine mem_biUnion.mpr ⟨j, ?_, mem_filter.mpr ⟨hn, hd⟩⟩
    obtain ⟨hpos, hle⟩ := mem_Ioc.mp hn
    exact mem_preimage.mpr (mem_Iic.mpr ((Nat.le_of_dvd hpos hd).trans hle))
  have hc := (card_le_card hsub).trans card_biUnion_le
  have hsum : Summable (fun i => (C.prime (i + k) : ℝ)⁻¹) :=
    (summable_nat_add_iff k).mpr hs
  refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr hc) (Nat.cast_nonneg N)).trans ?_
  rw [Nat.cast_sum, Finset.sum_div]
  refine le_trans (sum_le_sum fun i _ => ?_) (hsum.sum_le_tsum s (fun _ _ => by positivity))
  apply div_le_of_le_mul₀ (by positivity) (by positivity)
  unfold multiples
  rw [Nat.Ioc_filter_dvd_card_eq_div, mul_comm, ← div_eq_mul_inv]
  exact Nat.cast_div_le

private lemma proportion_approx (hs : C.Sparse) (P Q : ℕ → Prop) {k : ℕ}
    (h : ∀ n, ¬ C.exceptional k n → (P n ↔ Q n)) (N : ℕ) :
    dist (proportion P N) (proportion Q N) ≤ C.tailMass k := by
  have bound (R S : ℕ → Prop) (hrs : ∀ n, ¬ C.exceptional k n → R n → S n) :
      proportion R N - proportion S N ≤ proportion (C.exceptional k) N := by
    have hsub : (Ioc 0 N).filter R ⊆ (Ioc 0 N).filter (C.exceptional k) ∪ (Ioc 0 N).filter S := by
      intro n hn
      obtain ⟨hn, hr⟩ := mem_filter.mp hn
      by_cases he : C.exceptional k n
      · exact mem_union_left _ (mem_filter.mpr ⟨hn, he⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hn, hrs n he hr⟩)
    rw [sub_le_iff_le_add, proportion, proportion, proportion, ← add_div, ← Nat.cast_add]
    exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr ((card_le_card hsub).trans (card_union_le _ _))) (Nat.cast_nonneg N)
  rw [Real.dist_eq]
  exact le_trans (abs_sub_le_iff.mpr ⟨bound P Q fun n hn => (h n hn).mp,
    bound Q P fun n hn => (h n hn).mpr⟩) (C.proportion_exceptional_le hs k N)

theorem density_approx (hs : C.Sparse) (P Q : ℕ → Prop) {a b : ℝ}
    (hp : HasDensity P a) (hq : HasDensity Q b) {k : ℕ}
    (h : ∀ n, ¬ C.exceptional k n → (P n ↔ Q n)) : |a - b| ≤ C.tailMass k := by
  rw [← Real.dist_eq]
  exact le_of_tendsto' (hp.dist hq) (C.proportion_approx hs P Q h)

theorem density_limit (hs : C.Sparse) (P : ℕ → Prop) (Q : ℕ → ℕ → Prop) (a : ℕ → ℝ)
    (hq : ∀ k, HasDensity (Q k) (a k))
    (h : ∀ k n, ¬ C.exceptional k n → (P n ↔ Q k n)) :
    ∃ d : ℝ, HasDensity P d ∧ Tendsto a atTop (𝓝 d) := by
  have ht : Tendsto C.tailMass atTop (𝓝 0) := tendsto_sum_nat_add fun i => (C.prime i : ℝ)⁻¹
  have hc : CauchySeq (proportion P) := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    have he : 0 < ε / 3 := by positivity
    obtain ⟨k, hk⟩ := (ht.eventually (gt_mem_nhds he)).exists
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hq k).cauchySeq _ he
    refine ⟨N, fun m hm n hn => ?_⟩
    have hu := C.proportion_approx hs P (Q k) (h k)
    refine (dist_triangle4_right _ _ (proportion (Q k) m) (proportion (Q k) n)).trans_lt ?_
    linarith [hu m, hu n, hN m hm n hn]
  obtain ⟨d, hd⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨d, hd, tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) ?_ ht)⟩
  intro k
  rw [dist_comm, Real.dist_eq]
  exact C.density_approx hs P (Q k) hd (hq k) (h k)

end TorsionFields.RayWave.Code
