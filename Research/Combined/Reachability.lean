import Research.Combined.Book

namespace TorsionFields.Combined

variable {α : Type}

/-- A walk of `k` edges records both endpoints, even when `k = 0`. -/
private def walk (r : α → α → Prop) (d a b : α) (l : List α) (k : ℕ) : Prop :=
  l.length = k + 1 ∧ l.getD 0 d = a ∧ l.getD k d = b ∧
    ∀ j < k, r (l.getD j d) (l.getD (j + 1) d)

private lemma walk_iff (r : α → α → Prop) (d a b : α) :
    (∃ l k, walk r d a b l k) ↔ Relation.ReflTransGen r a b := by
  constructor
  · rintro ⟨l, k, -, rfl, rfl, h⟩
    induction k with
    | zero => exact .refl
    | succ k ih =>
      exact .tail (ih fun j hj => h j (Nat.lt_succ_of_lt hj)) (h k (Nat.lt_succ_self k))
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨[b], 0, rfl, rfl, rfl, fun j hj => (Nat.not_lt_zero j hj).elim⟩
    | @head a c hac _ ih =>
      obtain ⟨l, k, hl, rfl, hb, edges⟩ := ih
      refine ⟨a :: l, k + 1, congrArg Nat.succ hl, rfl, hb, ?_⟩
      intro j hj
      cases j with
      | zero => exact hac
      | succ j => exact edges j (Nat.lt_of_succ_lt_succ hj)

variable [Nonempty α] {A : Book α} {R : ℕ → α → α → Prop} {u w : ℕ → α}
    (hu : Listed A u) (hw : Listed A w)
    (heq : ∀ x y, Listed A x → Listed A y → Test (fun n => x n = y n))
    (hR : ∀ i x y, Idx i → Listed A x → Listed A y → Test (fun n => R (i n) (x n) (y n)))

include hu hw heq hR

lemma Test.reflTransGen : Test (fun n => Relation.ReflTransGen (R n) (u n) (w n)) := by
  obtain ⟨d⟩ := ‹Nonempty α›
  refine (Test.exBook A.lists (p := fun n l => ∃ k, walk (R n) d (u n) (w n) l k) ?_).congr
    fun n => walk_iff (R n) d (u n) (w n)
  refine Test.ex (r := fun n => walk (R n.unpair.1) d (u n.unpair.1) (w n.unpair.1)
    (A.lists.read n.unpair.2)) ?_
  have hi := Idx.left.comp .left
  have hl := Listed.read A.lists (Idx.right.comp .left)
  refine (hl.length.eq (Idx.right.add (.const 1))).and
    ((heq _ _ (hl.get (.const 0) d) (hu.comp hi)).and
      ((heq _ _ (hl.get .right d) (hw.comp hi)).and ?_))
  apply Test.all
  exact (Idx.right.lt (Idx.right.comp .left)).imp
    (hR _ _ _ (hi.comp .left) ((hl.comp .left).get .right d)
      ((hl.comp .left).get (Idx.right.add (.const 1)) d))

lemma Test.transGen : Test (fun n => Relation.TransGen (R n) (u n) (w n)) := by
  refine (Test.exBook A (p := fun n z => Relation.ReflTransGen (R n) (u n) z ∧ R n z (w n))
    ?_).congr fun _ => Relation.TransGen.tail'_iff.symm
  have hz := Listed.read A Idx.right
  refine (Test.reflTransGen (R := fun n => R n.unpair.1) (hu.comp .left) hz heq ?_).and
    (hR _ _ _ .left hz (hw.comp .left))
  exact fun _ x y hi => hR _ x y (Idx.left.comp hi)

end TorsionFields.Combined
