import Universal.Core

namespace TorsionFields
open Finset

/-- Integer vectors of length `n` and total absolute value at most `r`, counted
by the number of nonzero coordinates. -/
def l1BallCount (n r : ℕ) : ℕ :=
  ∑ i ∈ range (min n r + 1), n.choose i * (2^i * r.choose i)

/-- Count the admissible numerator arrays without enumerating them. -/
def blockCount (k : ℕ) : ℕ :=
  ∑ i : Fin (k - 1), l1BallCount ((k+1) * (i.val+2)) (8^k / (100*k^3))

theorem l1BallCount_eq_sum (n r b : ℕ) (hb : min n r ≤ b) :
    l1BallCount n r = ∑ i ∈ range (b + 1), n.choose i * (2^i * r.choose i) := by
  apply sum_subset (range_mono (Nat.succ_le_succ hb))
  intro i _ hi
  rw [mem_range] at hi
  by_cases hn : n < i
  · rw [Nat.choose_eq_zero_of_lt hn, zero_mul]
  · rw [Nat.choose_eq_zero_of_lt (show r < i by omega), mul_zero, mul_zero]

noncomputable section

private abbrev Ball (n r : ℕ) := {f : Fin n → ℤ // ∑ i, (f i).natAbs ≤ r}

private def digit {r : ℕ} (a : Fin (2*r+1)) : ℤ := (a.val : ℤ) - r

-- Split off one coordinate; its absolute value consumes part of the radius.
private def prepend (n r : ℕ) :
    (Σ a : Fin (2*r+1), Ball n (r - (digit a).natAbs)) → Ball (n+1) r
  | ⟨a, f⟩ => ⟨Fin.cons (digit a) f.val, by
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      have ha : (digit a).natAbs ≤ r := by unfold digit; omega
      have := f.property
      omega⟩

private def splitEquiv (n r : ℕ) :
    (Σ a : Fin (2*r+1), Ball n (r - (digit a).natAbs)) ≃ Ball (n+1) r :=
  Equiv.ofBijective (prepend n r) (by
    constructor
    · rintro ⟨a,f⟩ ⟨b,g⟩ h
      have hab := congrFun (congrArg Subtype.val h) 0
      simp only [prepend, Fin.cons_zero, digit] at hab
      have : a = b := Fin.ext (by omega)
      subst b
      congr 1
      apply Subtype.ext
      funext i
      simpa only [prepend, Fin.cons_succ] using congrFun (congrArg Subtype.val h) i.succ
    · rintro ⟨f,h⟩
      rw [Fin.sum_univ_succ] at h
      let a : Fin (2*r+1) := ⟨(f 0 + r).toNat, by omega⟩
      have ha : digit a = f 0 := by simp only [digit, a]; omega
      refine ⟨⟨a, ⟨fun i => f i.succ, ?_⟩⟩, ?_⟩
      · rw [ha]
        exact Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact h)
      apply Subtype.ext
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa only [prepend, Fin.cons_zero] using ha
      · simp only [prepend, Fin.cons_succ])

private instance ballFinite (n r : ℕ) : Finite (Ball n r) := by
  induction n generalizing r with
  | zero => exact Finite.of_subsingleton
  | succ n ih => exact Finite.of_equiv _ (splitEquiv n r)

-- A zero first entry leaves radius r; each smaller radius occurs twice.
private lemma card_succ (n r : ℕ) : Nat.card (Ball (n+1) r) =
    Nat.card (Ball n r) + 2 * ∑ j ∈ range r, Nat.card (Ball n j) := by
  rw [Nat.card_congr (splitEquiv n r).symm, Nat.card_sigma]
  let f := fun j => Nat.card (Ball n j)
  let g := fun j : ℕ => f (r - ((j : ℤ) - r).natAbs)
  have low : (∑ j ∈ range r, g j) = ∑ j ∈ range r, f j := by
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    exact congrArg f (by omega)
  have high : (∑ j ∈ range r, g (r + (j + 1))) = ∑ j ∈ range r, f j := by
    refine Eq.trans ?_ (sum_range_reflect f r)
    refine sum_congr rfl fun j _ => ?_
    exact congrArg f (by omega)
  change (∑ a : Fin (2*r+1), g a.val) = f r + 2 * ∑ j ∈ range r, f j
  rw [Fin.sum_univ_eq_sum_range, show 2*r+1 = r+(r+1) by omega,
    sum_range_add _ r (r+1), sum_range_succ' _ r, low, high]
  have center : g (r + 0) = f r := by simp [g]
  rw [center]
  omega

private lemma sum_choose_column (r i : ℕ) :
    (∑ j ∈ range r, j.choose i) = r.choose (i + 1) := by
  induction r with
  | zero => simp
  | succ r ih => rw [sum_range_succ, ih, Nat.choose_succ_succ, Nat.add_comm]

theorem card_l1_ball (n r : ℕ) :
    Nat.card {f : Fin n → ℤ // ∑ i, (f i).natAbs ≤ r} = l1BallCount n r := by
  rw [l1BallCount_eq_sum n r n (min_le_left ..)]
  change Nat.card (Ball n r) = _
  induction n generalizing r with
  | zero =>
    have base : Nat.card (Ball 0 r) = 1 :=
      Nat.card_eq_one_iff_exists.mpr ⟨⟨fun _ => 0, by simp⟩, fun _ => Subsingleton.elim _ _⟩
    rw [base]
    simp
  | succ n ih =>
    rw [card_succ]
    simp only [ih]
    have pascal := sum_choose_succ_mul (fun i _ => 2^i * r.choose i) n
    simp only [Nat.cast_id] at pascal
    rw [pascal]
    congr 1
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_sum, ← mul_sum, sum_choose_column, pow_succ]
    ring

private lemma budget_iff {k : ℕ} (hk : 2 ≤ k) (s : ℕ) :
    100*k^3*s ≤ 8^k ↔ s ≤ 8^k / (100*k^3) := by
  rw [Nat.le_div_iff_mul_le (by positivity : 0 < 100*k^3), Nat.mul_comm s]

private lemma sum_flat {n m : ℕ} (f : Fin (n*m) → ℤ) :
    (∑ i : Fin n, ∑ j : Fin m, (f (finProdFinEquiv (i,j))).natAbs) =
      ∑ i, (f i).natAbs := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv finProdFinEquiv _ _ fun _ => rfl

private def toBlock {k : ℕ} (hk : 2 ≤ k) :
    (Σ i : Fin (k - 1), Ball ((k+1)*(i.val+2)) (8^k / (100*k^3))) → Block k
  | ⟨i,f⟩ => ⟨i.val+2, by omega, by omega, fun j l => f.val (finProdFinEquiv (j,l)), by
      rw [budget_iff hk, sum_flat]
      exact f.property⟩

private lemma toBlock_bijective {k : ℕ} (hk : 2 ≤ k) : Function.Bijective (toBlock hk) := by
  constructor
  · rintro ⟨i,f⟩ ⟨j,g⟩ h
    have hv : i.val + 2 = j.val + 2 := congrArg Block.m h
    have : i = j := Fin.ext (by omega)
    subst j
    have hfg := eq_of_heq (Block.mk.inj h).2
    congr 1
    apply Subtype.ext
    funext t
    obtain ⟨⟨u,v⟩,rfl⟩ := finProdFinEquiv.surjective t
    exact congrFun (congrFun hfg u) v
  · rintro ⟨m,lo,hi,num,h⟩
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' lo
    let f : Fin ((k+1)*(i+2)) → ℤ :=
      fun t => num (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2
    have hf (u : Fin (k+1)) (v : Fin (i+2)) : f (finProdFinEquiv (u,v)) = num u v := by
      simp only [f, Equiv.symm_apply_apply]
    refine ⟨⟨⟨i, by omega⟩, ⟨f, ?_⟩⟩, ?_⟩
    · rw [← sum_flat]
      simp only [hf]
      exact (budget_iff hk _).mp h
    · simp only [toBlock, hf]

theorem blockCount_eq (k : ℕ) (hk : 2 ≤ k) : blockCount k = Fintype.card (Block k) := by
  rw [← Nat.card_eq_fintype_card,
    Nat.card_congr (Equiv.ofBijective _ (toBlock_bijective hk)).symm, Nat.card_sigma]
  exact sum_congr rfl fun _ _ => (card_l1_ball _ _).symm

end
end TorsionFields
