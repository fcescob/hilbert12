import Research.Combined.Grid

noncomputable section
namespace TorsionFields.Combined
open scoped Classical

namespace GridSum

-- A signed cell stores its magnitude and a sign flag, so the budget reads only magnitudes.
private def pack (z : ℤ) := Nat.pair z.natAbs (if 0 ≤ z then 0 else 1)

private def unpack (w : ℕ) : ℤ :=
  if w.unpair.2 = 0 then (w.unpair.1 : ℤ) else -(w.unpair.1 : ℤ)

private lemma unpack_pack (z : ℤ) : unpack (pack z) = z := by
  simp only [unpack, pack, Nat.unpair_pair]
  split <;> split <;> omega

private lemma magnitude (w : ℕ) : (unpack w).natAbs = w.unpair.1 := by
  unfold unpack
  split <;> simp

private def cell (t i j : ℕ) := (Book.tape t).getD (Nat.pair i j) 0

private def array (k m t : ℕ) (i : Fin (k+1)) (j : Fin m) := unpack (cell t i.val j.val)

private lemma array_onto (k m : ℕ) : Function.Surjective (array k m) := by
  intro a
  let word (s : Fin (Nat.pair (k+1) m)) : ℕ :=
    if h : s.val.unpair.1 < k+1 ∧ s.val.unpair.2 < m then
      pack (a ⟨_,h.1⟩ ⟨_,h.2⟩)
    else 0
  refine ⟨Encodable.encode (List.ofFn word), ?_⟩
  funext i j
  have h : Nat.pair i.val j.val < (List.ofFn word).length := by
    rw [List.length_ofFn]
    exact (Nat.pair_lt_pair_left j.val i.isLt).trans (Nat.pair_lt_pair_right _ j.isLt)
  unfold array cell
  rw [Book.tape_encode, List.getD_eq_getElem _ 0 h, List.getElem_ofFn]
  simp [word, Nat.le_of_lt_succ i.isLt, j.isLt, unpack_pack]

private def Valid (k m t : ℕ) : Prop :=
  2 ≤ m ∧ m ≤ k ∧ 100 * k^3 * (∑ i, ∑ j, (array k m t i j).natAbs) ≤ 8^k

private def build {k : ℕ} (hk : 2 ≤ k) (m t : ℕ) : Block k :=
  if h : Valid k m t then ⟨m,h.1,h.2.1,array k m t,h.2.2⟩ else zeroBlock hk

private def decode {k : ℕ} (hk : 2 ≤ k) (c : ℕ) := build hk c.unpair.1 c.unpair.2

private lemma decode_onto {k : ℕ} (hk : 2 ≤ k) : Function.Surjective (decode hk) := by
  rintro ⟨m,lo,hi,a,budget⟩
  obtain ⟨t,rfl⟩ := array_onto k m a
  have h : Valid k m t := ⟨lo,hi,budget⟩
  refine ⟨Nat.pair m t, ?_⟩
  rw [decode, Nat.unpair_pair, build, dite_eq_left h]

variable {k m t i j c : ℕ → ℕ}

private lemma cell_idx (ht : Idx t) (hi : Idx i) (hj : Idx j) :
    Idx (fun n => cell (t n) (i n) (j n)) := by
  have h : Primrec₂ (fun x y => (Book.tape x).getD y 0) :=
    Primrec₂.mk ((Primrec.list_getD 0).comp (Book.tape_primrec.comp Primrec.fst) Primrec.snd)
  exact Idx.map₂ h ht (hi.pair hj)

private lemma unpack_row (hc : Idx c) : Row (fun n => (unpack (c n) : ℂ)) := by
  have ha := (Idx.left.comp hc).row
  refine (((Idx.right.comp hc).eq (.const 0)).ite ha ha.neg).congr fun n => ?_
  simp [unpack, apply_ite Int.cast]

private lemma sum_fin (hk : Idx k) {f : ℕ → ℕ → ℕ}
    (hf : Idx (fun n => f n.unpair.1 n.unpair.2)) :
    Idx (fun n => ∑ i : Fin (k n), f n i.val) := by
  refine (Row.sum_range (b := fun n i => (f n i : ℂ)) hk hf.row).congr fun n => ?_
  simp only [Fin.sum_univ_eq_sum_range, Nat.cast_sum]

private lemma valid_test (hk : Idx k) (hm : Idx m) (ht : Idx t) :
    Test (fun n => Valid (k n) (m n) (t n)) := by
  refine ((Idx.const 2).le hm).and ((hm.le hk).and ?_)
  refine (((Idx.const 100).mul (hk.pow (.const 3))).mul ?_).le ((Idx.const 8).pow hk)
  refine sum_fin (hk.add (.const 1))
    (f := fun n i => ∑ j : Fin (m n), (unpack (cell (t n) i j.val)).natAbs) ?_
  refine sum_fin (hm.comp .left)
    (f := fun n j => (unpack (cell (t n.unpair.1) n.unpair.2 j)).natAbs) ?_
  exact (Idx.left.comp (cell_idx ((ht.comp .left).comp .left) (Idx.right.comp .left) .right)).congr
    fun _ => (magnitude _).symm

private lemma build_grid (hk : Idx k) (hk2 : ∀ n, 2 ≤ k n) (hm : Idx m) (ht : Idx t) :
    GridRow (fun n => build (hk2 n) (m n) (t n)) := by
  have hv := valid_test hk hm ht
  constructor
  · refine (Idx.ite hv hm (.const 2)).congr fun n => ?_
    by_cases h : Valid (k n) (m n) (t n) <;> simp [build, h, zeroBlock]
  · intro l a b hl ha hb
    have hr := (ha.lt ((hk.comp hl).add (.const 1))).and (hb.lt (hm.comp hl))
    refine (((hv.comp hl).and hr).ite (unpack_row (cell_idx (ht.comp hl) ha hb)) .zero).congr
      fun n => ?_
    simp only [build]
    by_cases h : Valid (k (l n)) (m (l n)) (t (l n))
    · rw [dite_eq_left h]
      by_cases h' : a n < k (l n)+1 ∧ b n < m (l n)
      · simp only [h, true_and, h', ite_true, entry, dite_eq_left h', array]
      · simp only [h, true_and, h', ite_false, entry, dite_false]
    · rw [dite_eq_right h]
      simp [h, entry, zeroBlock]

private lemma decode_grid (hk : Idx k) (hk2 : ∀ n, 2 ≤ k n) (hc : Idx c) :
    GridRow (fun n => decode (hk2 n) (c n)) :=
  build_grid hk hk2 (Idx.left.comp hc) (Idx.right.comp hc)

private lemma entry_alg {r : ℕ} (b : Block r) (a d : ℕ) : IsAlgebraic ℚ (entry b a d) := by
  unfold entry
  split
  · exact isAlgebraic_intCast _
  · exact isAlgebraic_zero

private lemma eq_iff {r : ℕ} (b b' : Block r) :
    b = b' ↔ b.m = b'.m ∧ ∀ s : ℕ, entry b s.unpair.1 s.unpair.2 = entry b' s.unpair.1 s.unpair.2 := by
  constructor
  · rintro rfl
    exact ⟨rfl, fun _ => rfl⟩
  · obtain ⟨u,lo,hi,a,ha⟩ := b
    obtain ⟨v,lo',hi',a',ha'⟩ := b'
    rintro ⟨hm,he⟩
    change u = v at hm
    subst v
    have e : a = a' := by
      funext x y
      simpa [entry, x.isLt, y.isLt] using he (Nat.pair x.val y.val)
    subst a'
    rfl

private lemma eq_test {b b' : ∀ n, Block (k n)} (hb : GridRow b) (hb' : GridRow b') :
    Test (fun n => b n = b' n) := by
  refine ((hb.m.eq hb'.m).and (Test.all (r := fun n s =>
    entry (b n) s.unpair.1 s.unpair.2 = entry (b' n) s.unpair.1 s.unpair.2) ?_)).congr
      fun n => (eq_iff (b n) (b' n)).symm
  exact (hb.coeff .left (Idx.left.comp .right) (Idx.right.comp .right)).eq
    (hb'.coeff .left (Idx.left.comp .right) (Idx.right.comp .right))
    (fun _ => entry_alg _ _ _) (fun _ => entry_alg _ _ _)

-- Keep just the least code of each block, including the block used to totalize decoding.
private def first {r : ℕ} (hr : 2 ≤ r) (b : Block r) := least (fun j => decode hr j = b)

private lemma decode_first {r : ℕ} (hr : 2 ≤ r) (b : Block r) : decode hr (first hr b) = b :=
  least_spec (decode_onto hr b)

private lemma first_idx (hk : Idx k) (hk2 : ∀ n, 2 ≤ k n) (hc : Idx c) :
    Idx (fun n => first (hk2 n) (decode (hk2 n) (c n))) := by
  refine Idx.least (r := fun n x => decode (hk2 n) x = decode (hk2 n) (c n)) ?_
  exact eq_test (decode_grid (hk.comp .left) _ .right) (decode_grid (hk.comp .left) _ (hc.comp .left))

end GridSum

open GridSum

/-- Sum over blocks without counting redundant representations of the same array. -/
theorem Row.sum_blocks {k : ℕ → ℕ} (hk : Idx k) (hk2 : ∀ n, 2 ≤ k n)
    (f : ∀ n, Block (k n) → ℂ)
    (hf : ∀ (i : ℕ → ℕ), Idx i → ∀ (b : ∀ n, Block (k (i n))), GridRow b →
      Row (fun n => f (i n) (b n))) : Row (fun n => ∑ b : Block (k n), f n b) := by
  refine Row.sum (b := fun n c => if c = GridSum.first (hk2 n) (decode (hk2 n) c) then
    f n (decode (hk2 n) c) else 0) ?_ ?_
  · exact (Idx.right.eq (first_idx (hk.comp .left) (fun n => hk2 n.unpair.1) .right)).ite
      (hf _ .left _ (decode_grid (hk.comp .left) (fun n => hk2 n.unpair.1) .right)) .zero
  · intro n
    have hinj : Function.Injective (GridSum.first (hk2 n)) :=
      Function.LeftInverse.injective (decode_first _)
    rw [← hinj.hasSum_iff]
    · simpa only [Function.comp_def, decode_first, ite_true] using hasSum_fintype (f n)
    · exact fun c hc => ite_eq_right (fun h => hc ⟨_,h.symm⟩)

theorem Idx.card_blocks {k : ℕ → ℕ} (hk : Idx k) (hk2 : ∀ n, 2 ≤ k n) :
    Idx (fun n => Fintype.card (Block (k n))) := by
  simpa [Idx] using Row.sum_blocks hk hk2 (fun _ _ => 1) (fun _ _ _ _ => Row.one)

end TorsionFields.Combined
