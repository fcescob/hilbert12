import Research.Combined.Book
import Research.Combined.Transitions

noncomputable section
namespace TorsionFields.Combined
open scoped Classical

private def firstInMean (s : Set ℂ) (y : ℕ → ℂ) (k : ℕ) : Prop :=
  y k ∈ s ∧ ∀ j < k, y j ≠ y k

private lemma hasSum_firstInMean {s : Set ℂ} {y : ℕ → ℂ} (hs : s.Finite)
    (hc : s ⊆ Set.range y) (f : ℂ → ℂ) :
    HasSum (fun k => if firstInMean s y k then f (y k) else 0) (∑ z ∈ hs.toFinset, f z) := by
  let t := {k | firstInMean s y k}
  have hi : Set.InjOn y t := by
    intro k hk l hl he
    exact le_antisymm (le_of_not_gt fun h => hk.2 _ h he.symm)
      (le_of_not_gt fun h => hl.2 _ h he)
  have ht : t.Finite := Set.Finite.of_injOn (f := y) (fun _ hk => hk.1) hi hs
  convert hasSum_sum_of_ne_finset_zero (L := .unconditional ℕ) (s := ht.toFinset)
    (f := fun k => if firstInMean s y k then f (y k) else 0)
    (fun _ hk => ite_eq_right (mt ht.mem_toFinset.mpr hk)) using 1
  symm
  refine Finset.sum_bij (fun k _ => y k) ?_ ?_ ?_ ?_
  · exact fun _ hk => hs.mem_toFinset.mpr (ht.mem_toFinset.mp hk).1
  · exact fun _ hk _ hl => hi (ht.mem_toFinset.mp hk) (ht.mem_toFinset.mp hl)
  · intro z hz
    have hz' := hs.mem_toFinset.mp hz
    have h : ∃ k, y k = z := hc hz'
    refine ⟨Nat.find h, ht.mem_toFinset.mpr ?_, Nat.find_spec h⟩
    exact ⟨(Nat.find_spec h).symm ▸ hz', fun _ hj he =>
      Nat.find_min h hj (he.trans (Nat.find_spec h))⟩
  · exact fun _ hk => ite_eq_left (ht.mem_toFinset.mp hk)

/-- Read the mean over a finite set from a possibly redundant enumeration. -/
theorem row_distinctMean {S : ℕ → Set ℂ} {y : ℕ → ℕ → ℂ}
    (hs : ∀ n, (S n).Finite) (hc : ∀ n, S n ⊆ Set.range (y n))
    (ha : ∀ n k, IsAlgebraic ℚ (y n k))
    (hy : Row (fun n => y n.unpair.1 n.unpair.2))
    (ht : Test (fun n => y n.unpair.1 n.unpair.2 ∈ S n.unpair.1)) :
    Row (fun n => distinctMean (S n)) := by
  have first : Test (fun n => firstInMean (S n.unpair.1) (y n.unpair.1) n.unpair.2) := by
    unfold firstInMean
    apply ht.and
    refine Test.all (r := fun n j => j < n.unpair.2 → y n.unpair.1 j ≠ y n.unpair.1 n.unpair.2) ?_
    apply (Idx.right.lt (Idx.right.comp .left)).imp
    have hj : Row (fun n => y n.unpair.1.unpair.1 n.unpair.2) := by
      simpa only [Nat.unpair_pair] using hy.comp ((Idx.left.comp .left).pair .right)
    exact (hj.eq (hy.comp .left) (fun _ => ha _ _) (fun _ => ha _ _)).not
  have sum (f : ℂ → ℂ) (hf : Row (fun n => f (y n.unpair.1 n.unpair.2))) :
      Row (fun n => ∑ z ∈ (hs n).toFinset, f z) :=
    Row.sum (b := fun n k => if firstInMean (S n) (y n) k then f (y n k) else 0)
      (first.ite hf .zero) (fun n => hasSum_firstInMean (hs n) (hc n) f)
  have count : Row (fun n => ((S n).ncard : ℂ)) := by
    refine (sum (fun _ => 1) .one).congr fun n => ?_
    simp [Set.ncard_eq_toFinset_card _ (hs n)]
  refine ((sum (fun z => z) hy).mul (count.inv₀ (fun _ => isAlgebraic_natCast _))).congr fun n => ?_
  rw [distinctMean, finsum_mem_eq_finite_toFinset_sum _ (hs n), div_eq_mul_inv]

end TorsionFields.Combined
