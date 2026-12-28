import Research.Combined.Series

/-! Logical operations on the coefficients of the analytic expression, with the original
unconditional convergence semantics. In particular a quantified bit uses a product of
zeroes and ones, and integer selection a sum with at most one nonzero entry. -/
noncomputable section
namespace TorsionFields.Combined
open scoped Classical

variable {f g : ℕ → ℂ} {i j : ℕ → ℕ} {p q : ℕ → Prop}

lemma Idx.congr (h : Idx i) (he : ∀ n, i n = j n) : Idx j := funext he ▸ h
lemma Test.congr (h : Test p) (he : ∀ n, p n ↔ q n) : Test q := (funext fun n => propext (he n)) ▸ h

lemma Test.const (a : Prop) : Test (fun _ => a) := by
  by_cases ha : a
  · simpa only [Test, ite_eq_left ha] using Row.one
  · simpa only [Test, ite_eq_right ha] using Row.zero

lemma Test.not (h : Test p) : Test (fun n => ¬ p n) := by
  refine (Row.one.sub h.row).congr ?_
  intro n
  by_cases a : p n <;> simp [a]

lemma Test.and (h : Test p) (k : Test q) : Test (fun n => p n ∧ q n) := by
  refine (h.row.mul k.row).congr ?_
  intro n
  by_cases a : p n <;> simp [a]

lemma Test.or (h : Test p) (k : Test q) : Test (fun n => p n ∨ q n) :=
  (h.not.and k.not).not.congr (by intro n; tauto)

lemma Test.imp (h : Test p) (k : Test q) : Test (fun n => p n → q n) :=
  (h.not.or k).congr (by intro n; tauto)

lemma Test.iff (h : Test p) (k : Test q) : Test (fun n => p n ↔ q n) :=
  ((h.imp k).and (k.imp h)).congr (by intro n; tauto)

lemma Test.ite [DecidablePred p] (hp : Test p) (hf : Row f) (hg : Row g) :
    Row (fun n => if p n then f n else g n) := by
  refine ((hp.row.mul hf).add (hp.not.row.mul hg)).congr ?_
  intro n
  by_cases h : p n <;> simp [h]

lemma Row.inv₀ (hf : Row f) (ha : ∀ n, IsAlgebraic ℚ (f n)) : Row (fun n => (f n)⁻¹) := by
  have p := hf.eq .zero ha (fun _ => isAlgebraic_zero)
  have t := (p.ite Row.one hf).inv (by intro n; split <;> simp_all only [ne_eq, one_ne_zero, not_false_eq_true])
  refine (p.ite Row.zero t).congr ?_
  intro n
  split <;> simp_all only [inv_zero]

lemma Test.all {r : ℕ → ℕ → Prop} (h : Test (fun n => r n.unpair.1 n.unpair.2)) :
    Test (fun n => ∀ j, r n j) := by
  refine Row.prod (b := fun n j => if r n j then 1 else 0) h.row ?_
  intro n
  by_cases hn : ∀ j, r n j
  · simp only [ite_eq_left hn, ite_eq_left (hn _)]
    exact hasProd_one
  · rw [ite_eq_right hn]
    obtain ⟨j,hj⟩ := not_forall.mp hn
    exact hasProd_zero_of_exists_eq_zero ⟨j,ite_eq_right hj⟩

lemma Test.ex {r : ℕ → ℕ → Prop} (h : Test (fun n => r n.unpair.1 n.unpair.2)) :
    Test (fun n => ∃ j, r n j) := by
  exact ((Test.all (r := fun n j => ¬ r n j) h.not).not).congr fun n => by simp

lemma Idx.eq (hi : Idx i) (hj : Idx j) : Test (fun n => i n = j n) :=
  (hi.row.eq hj.row (fun _ => isAlgebraic_natCast _) (fun _ => isAlgebraic_natCast _)).congr
    (fun _ => Nat.cast_inj)

lemma Idx.add (hi : Idx i) (hj : Idx j) : Idx (fun n => i n + j n) :=
  (hi.row.add hj.row).congr fun _ => (Nat.cast_add _ _).symm
lemma Idx.mul (hi : Idx i) (hj : Idx j) : Idx (fun n => i n * j n) :=
  (hi.row.mul hj.row).congr fun _ => (Nat.cast_mul _ _).symm
lemma Idx.pow (hi : Idx i) (hj : Idx j) : Idx (fun n => i n ^ j n) :=
  (hi.row.pow hj).congr fun _ => (Nat.cast_pow _ _).symm

lemma Idx.le (hi : Idx i) (hj : Idx j) : Test (fun n => i n ≤ j n) :=
  (Test.ex (r := fun n k => j n = i n + k)
    ((hj.comp .left).eq ((hi.comp .left).add .right))).congr (fun _ => le_iff_exists_add.symm)

lemma Idx.lt (hi : Idx i) (hj : Idx j) : Test (fun n => i n < j n) := (hj.le hi).not.congr
  (fun _ => not_le)

lemma Idx.of_graph (h : Test (fun n => n.unpair.2 = i n.unpair.1)) : Idx i := by
  refine Row.sum (b := fun n k => if k = i n then (k:ℂ) else 0) (h.ite Idx.right.row .zero) ?_
  intro n
  convert hasSum_ite_eq (i n) (i n : ℂ) using 1
  funext k
  split <;> simp_all only

lemma Idx.pair (hi : Idx i) (hj : Idx j) : Idx (fun n => Nat.pair (i n) (j n)) := by
  apply Idx.of_graph
  refine (((Idx.left.comp .right).eq (hi.comp .left)).and
    ((Idx.right.comp .right).eq (hj.comp .left))).congr fun n => ?_
  constructor
  · rintro ⟨h,k⟩
    rw [← h, ← k, Nat.pair_unpair]
  · intro h
    rw [h, Nat.unpair_pair]
    exact ⟨rfl,rfl⟩

lemma Idx.map₂ {u : ℕ → ℕ → ℕ} (h : Primrec₂ u) (hi : Idx i) (hj : Idx j) :
    Idx (fun n => u (i n) (j n)) := by
  have h' : Primrec (fun n : ℕ => u n.unpair.1 n.unpair.2) :=
    h.comp (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair)
  exact ((Idx.prim h').comp (hi.pair hj)).congr fun _ => by rw [Nat.unpair_pair]

lemma Idx.ite [DecidablePred p] (hp : Test p) (hi : Idx i) (hj : Idx j) :
    Idx (fun n => if p n then i n else j n) :=
  (hp.ite hi.row hj.row).congr (fun n => by by_cases h : p n <;> simp [h])

lemma Row.sum_range {b : ℕ → ℕ → ℂ} (hi : Idx i)
    (h : Row (fun n => b n.unpair.1 n.unpair.2)) :
    Row (fun n => ∑ j ∈ Finset.range (i n), b n j) := by
  refine Row.sum (b := fun n j => if j < i n then b n j else 0)
    ((Idx.right.lt (hi.comp .left)).ite h .zero) ?_
  intro n
  convert hasSum_sum_of_ne_finset_zero (L := .unconditional ℕ) (s := Finset.range (i n))
    (f := fun j => if j < i n then b n j else 0)
    (fun j hj => ite_eq_right (mt Finset.mem_range.mpr hj)) using 1
  exact Finset.sum_congr rfl fun j hj => (ite_eq_left (Finset.mem_range.mp hj)).symm

lemma Row.prod_range {b : ℕ → ℕ → ℂ} (hi : Idx i)
    (h : Row (fun n => b n.unpair.1 n.unpair.2)) :
    Row (fun n => ∏ j ∈ Finset.range (i n), b n j) := by
  refine Row.prod (b := fun n j => if j < i n then b n j else 1)
    ((Idx.right.lt (hi.comp .left)).ite h .one) ?_
  intro n
  convert hasProd_prod_of_ne_finset_one (L := .unconditional ℕ) (s := Finset.range (i n))
    (f := fun j => if j < i n then b n j else 1)
    (fun j hj => ite_eq_right (mt Finset.mem_range.mpr hj)) using 1
  exact Finset.prod_congr rfl fun j hj => (ite_eq_left (Finset.mem_range.mp hj)).symm

lemma Test.least {r : ℕ → ℕ → Prop} (h : Test (fun n => r n.unpair.1 n.unpair.2)) :
    Test (fun n => r n.unpair.1 n.unpair.2 ∧ ∀ j < n.unpair.2, ¬r n.unpair.1 j) := by
  apply h.and
  refine Test.all (r := fun n j => j < n.unpair.2 → ¬r n.unpair.1 j) ?_
  apply (Idx.right.lt (Idx.right.comp .left)).imp
  simpa only [Nat.unpair_pair] using h.not.comp ((Idx.left.comp .left).pair .right)

lemma Row.first {r : ℕ → ℕ → Prop} {b : ℕ → ℕ → ℂ}
    (h : Test (fun n => r n.unpair.1 n.unpair.2))
    (hrow : Row (fun n => b n.unpair.1 n.unpair.2))
    (spec : ∀ n k, r n k → (∀ j < k, ¬r n j) → b n k = f n)
    (absent : ∀ n, (∀ k, ¬r n k) → f n = 0) : Row f := by
  refine Row.sum (b := fun n k => if r n k ∧ ∀ j < k, ¬r n j then b n k else 0)
    ((Test.least (r := r) h).ite hrow .zero) ?_
  intro n
  by_cases hn : ∃ k, r n k
  · convert hasSum_ite_eq (Nat.find hn) (f n) using 1
    funext j
    by_cases hj : j = Nat.find hn
    · subst j
      have hm (j : ℕ) (hj : j < Nat.find hn) : ¬r n j := Nat.find_min hn hj
      rw [ite_eq_left ⟨Nat.find_spec hn,hm⟩, ite_eq_left rfl, spec _ _ (Nat.find_spec hn) hm]
    · have hnot : ¬(r n j ∧ ∀ l < j, ¬r n l) := by
        rintro ⟨hr,hm⟩
        exact hj (le_antisymm (le_of_not_gt (fun hl => hm _ hl (Nat.find_spec hn))) (Nat.find_min' hn hr))
      rw [ite_eq_right hnot, ite_eq_right hj]
  · have hm := not_exists.mp hn
    simp only [hm, false_and, ite_false, absent _ hm]
    exact hasSum_zero

end TorsionFields.Combined
