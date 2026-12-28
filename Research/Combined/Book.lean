import Research.Combined.Tests

/-! Read countable arithmetic inputs in fixed coordinates. Presentations may be redundant;
no equality test or canonical representative is implicit in this definition. -/
noncomputable section
namespace TorsionFields.Combined
open scoped Classical

/-- A surjective numbering. Further lemmas account for every operation on its codes. -/
structure Book (α : Type) where
  read : ℕ → α
  onto : Function.Surjective read

variable {α β : Type} {A : Book α} {B : Book β} {x y : ℕ → α} {i j : ℕ → ℕ}

def Listed (A : Book α) (x : ℕ → α) : Prop :=
  ∃ i : ℕ → ℕ, Idx i ∧ ∀ n, A.read (i n) = x n

lemma Listed.read (A : Book α) (hi : Idx i) : Listed A (fun n => A.read (i n)) :=
  ⟨i,hi,fun _ => rfl⟩

lemma Listed.const (A : Book α) (a : α) : Listed A (fun _ => a) := by
  obtain ⟨k,hk⟩ := A.onto a
  exact ⟨_,Idx.const k,fun _ => hk⟩

lemma Listed.comp (hx : Listed A x) (hi : Idx i) : Listed A (fun n => x (i n)) := by
  obtain ⟨j,hj,h⟩ := hx
  exact ⟨_,hj.comp hi,fun n => h (i n)⟩

lemma Listed.congr (hx : Listed A x) (he : ∀ n, x n = y n) : Listed A y := funext he ▸ hx

lemma Test.allBook (A : Book α) {p : ℕ → α → Prop}
    (h : Test (fun n => p n.unpair.1 (A.read n.unpair.2))) : Test (fun n => ∀ a, p n a) :=
  (Test.all (r := fun n k => p n (A.read k)) h).congr fun _ => A.onto.forall.symm

lemma Test.exBook (A : Book α) {p : ℕ → α → Prop}
    (h : Test (fun n => p n.unpair.1 (A.read n.unpair.2))) : Test (fun n => ∃ a, p n a) :=
  (Test.ex (r := fun n k => p n (A.read k)) h).congr fun _ => A.onto.exists.symm

lemma Test.allFinite [Finite α] {p : ℕ → α → Prop} (h : ∀ a, Test (fun n => p n a)) :
    Test (fun n => ∀ a, p n a) := by
  let : Fintype α := Fintype.ofFinite _
  suffices ∀ s : Finset α, Test (fun n => ∀ a ∈ s, p n a) by simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using Test.const True
  | @insert a s _ ih => simpa using (h a).and ih

lemma Test.existsFinite [Finite α] {p : ℕ → α → Prop} (h : ∀ a, Test (fun n => p n a)) :
    Test (fun n => ∃ a, p n a) :=
  (Test.allFinite (p := fun n a => ¬p n a) (fun a => (h a).not)).not.congr (fun _ => by simp)

/-- Totalize a least search by zero when the predicate has no witness. -/
def least (p : ℕ → Prop) : ℕ := if h : ∃ k, p k then Nat.find h else 0

lemma least_spec {p : ℕ → Prop} (h : ∃ k, p k) : p (least p) := by
  rw [least, dite_eq_left h]
  exact Nat.find_spec h

lemma least_min {p : ℕ → Prop} {k : ℕ} (hk : p k) : least p ≤ k := by
  have h : ∃ j, p j := ⟨k,hk⟩
  rw [least, dite_eq_left h]
  exact Nat.find_min' h hk

lemma Idx.least {r : ℕ → ℕ → Prop} (h : Test (fun n => r n.unpair.1 n.unpair.2)) :
    Idx (fun n => Combined.least (r n)) := by
  refine Row.first (r := r) (b := fun _ k => (k : ℂ)) h Idx.right.row ?_ ?_
  · intro n j hj hm
    obtain ⟨h₁,h₂⟩ := And.intro (least_min hj) (least_spec (show ∃ j, r n j from ⟨j,hj⟩))
    exact congrArg Nat.cast (le_antisymm (le_of_not_gt fun hj' => hm _ hj' h₂) h₁)
  · intro n h
    simp [Combined.least, not_exists.mpr h]

lemma Listed.of_test (A : Book α) (h : Test (fun n => A.read n.unpair.2 = x n.unpair.1)) :
    Listed A x :=
  ⟨_,Idx.least (r := fun n k => A.read k = x n) h, fun n => least_spec (A.onto (x n))⟩

namespace Book

def prod (A : Book α) (B : Book β) : Book (α × β) where
  read n := (A.read n.unpair.1, B.read n.unpair.2)
  onto := by
    rintro ⟨x,y⟩
    obtain ⟨a,rfl⟩ := A.onto x
    obtain ⟨b,rfl⟩ := B.onto y
    exact ⟨Nat.pair a b,by simp only [Nat.unpair_pair]⟩

def image (A : Book α) (f : α → β) (hf : Function.Surjective f) : Book β :=
  ⟨fun n => f (A.read n),hf.comp A.onto⟩

def tape (n : ℕ) : List ℕ := (Encodable.decode n).getD []

theorem tape_primrec : Primrec tape := Primrec.option_getD.comp Primrec.decode (Primrec.const [])

@[simp] theorem tape_encode (l : List ℕ) : tape (Encodable.encode l) = l := by simp [tape]

def lists (A : Book α) : Book (List α) where
  read n := (tape n).map A.read
  onto l := ⟨Encodable.encode (l.map (Function.surjInv A.onto)), by
    simp only [tape_encode, List.map_map, Function.comp_surjInv, List.map_id]⟩

end Book

lemma Listed.fst {z : ℕ → α × β} (h : Listed (A.prod B) z) : Listed A (fun n => (z n).1) := by
  obtain ⟨i,hi,he⟩ := h
  exact ⟨_,Idx.left.comp hi,fun n => congrArg Prod.fst (he n)⟩

lemma Listed.snd {z : ℕ → α × β} (h : Listed (A.prod B) z) : Listed B (fun n => (z n).2) := by
  obtain ⟨i,hi,he⟩ := h
  exact ⟨_,Idx.right.comp hi,fun n => congrArg Prod.snd (he n)⟩

lemma Listed.pair {w : ℕ → β} (hx : Listed A x) (hw : Listed B w) :
    Listed (A.prod B) (fun n => (x n,w n)) := by
  obtain ⟨i,hi,he⟩ := hx
  obtain ⟨j,hj,hf⟩ := hw
  exact ⟨_,hi.pair hj,fun n => by simp [Book.prod,he,hf]⟩

lemma Listed.lift {f : α → β} {hf : Function.Surjective f} {z : ℕ → β}
    (h : Listed (A.image f hf) z) : ∃ w, Listed A w ∧ ∀ n, f (w n) = z n := by
  obtain ⟨i,hi,he⟩ := h
  exact ⟨_,Listed.read A hi,he⟩

lemma Listed.length {l : ℕ → List α} (hl : Listed A.lists l) : Idx (fun n => (l n).length) := by
  obtain ⟨i,hi,he⟩ := hl
  exact ((Idx.prim (Primrec.list_length.comp Book.tape_primrec)).comp hi).congr
    fun n => by rw [← he]; simp [Book.lists]

lemma Listed.get {l : ℕ → List α} (hl : Listed A.lists l) (hi : Idx i) (a : α) :
    Listed A (fun n => (l n).getD (i n) a) := by
  obtain ⟨j,hj,he⟩ := hl
  obtain ⟨k,rfl⟩ := A.onto a
  have hd : Primrec₂ (fun m r => (Book.tape m).getD r k) :=
    Primrec₂.mk ((Primrec.list_getD k).comp (Book.tape_primrec.comp Primrec.fst) Primrec.snd)
  refine ⟨_,Idx.map₂ hd hj hi, fun n => ?_⟩
  simp only [← he, Book.lists, List.getD_map]

end TorsionFields.Combined
