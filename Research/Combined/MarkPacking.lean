import Research.Combined.Marks
import Research.Combined.RayLabels

noncomputable section
namespace TorsionFields.Combined
open NumberField Hilbert12
open scoped Classical

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]

private lemma test_zero_ideal {I : ℕ → Ideal (𝓞 K)} (h : Listed (ideals K) I) :
    Test (fun n => I n = ⊥) := by
  obtain ⟨p,hp,e⟩ := h.lift
  refine ((hp.fst.integer.eq (.const 0)).and (hp.snd.integer.eq (.const 0))).congr fun n => ?_
  rw [← e n]
  simp

/-- Use the unit ideal for the zero code and the empty set for unused sign codes. -/
private lemma exists_modulusBook (K : Type) [Field K] [NumberField K] [Algebra K ℂ] :
    ∃ A : Book (Modulus K), ∀ {m}, Listed A m → ModSeq m := by
  let code (s : Finset (K →+* ℝ)) := (Fintype.equivFin _ s).val
  have hc : Function.Injective code := fun _ _ he =>
    (Fintype.equivFin _).injective (Fin.ext he)
  let places (j : ℕ) := Finset.univ.filter fun v : K →+* ℝ =>
    ∃ s, code s = j ∧ v ∈ s
  have hplaces (s) : places (code s) = s := by
    ext v
    simp [places, hc.eq_iff]
  let make (I : Ideal (𝓞 K)) (j : ℕ) : Modulus K :=
    ⟨if I = ⊥ then 1 else I, by split; exact one_ne_zero; assumption, places j⟩
  let A : Book (Modulus K) := {
    read := fun n => make ((ideals K).read n.unpair.1) n.unpair.2
    onto := by
      rintro ⟨I,hI,s⟩
      obtain ⟨i,hi⟩ := (ideals K).onto I
      exact ⟨Nat.pair i (code s), by simp [make, hi, hI, hplaces]⟩ }
  refine ⟨A, ?_⟩
  rintro m ⟨i,hi,e⟩
  have hz := test_zero_ideal (Listed.read (ideals K) (Idx.left.comp hi))
  obtain ⟨k,hk⟩ := (ideals K).onto 1
  refine ⟨⟨_,Idx.ite hz (.const k) (Idx.left.comp hi),fun n => ?_⟩, ?_⟩
  · simp only [← e n, A, make, apply_ite (ideals K).read, hk]
  · intro v
    refine (Test.existsFinite (p := fun n s => code s = (i n).unpair.2 ∧ v ∈ s)
      (fun s => ((Idx.const (code s)).eq (Idx.right.comp hi)).and (.const _))).congr fun n => ?_
    rw [← e n]
    simp only [A, make, places, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Pack a ray-invariant family into one row indexed by the five-scalar records. -/
theorem exists_record_row (f : Modulus K → Ideal (𝓞 K) → ℂ)
    (hRead : ∀ {i m I}, Idx i → ModSeq m → Listed (ideals K) I →
      Test (fun n => Reads (i n) (m n) (I n)))
    (hRow : ∀ {m I}, ModSeq m → Listed (ideals K) I → Row (fun n => f (m n) (I n)))
    (hEq : ∀ m I J, SameRay m I J → f m I = f m J) :
    ∃ w : ℕ → ℂ, Row w ∧ (∀ n m I, Reads n m I → w n = f m I) ∧
      (∀ n, (¬∃ m : Modulus K, ∃ I, Reads n m I) → w n = 0) := by
  let w (n : ℕ) := if h : ∃ m : Modulus K, ∃ I, Reads n m I then
    f h.choose h.choose_spec.choose else 0
  have hw (n m I) (hr : Reads n m I) : w n = f m I := by
    have h : ∃ m : Modulus K, ∃ I, Reads n m I := ⟨m,I,hr⟩
    simp only [w, dite_eq_left h]
    obtain ⟨em,he⟩ := reads_unique h.choose_spec.choose_spec hr
    subst m
    exact hEq _ _ _ he
  have hz (n) (hn : ¬∃ m : Modulus K, ∃ I, Reads n m I) : w n = 0 := dite_eq_right hn
  refine ⟨w,?_,hw,hz⟩
  obtain ⟨A,hA⟩ := exists_modulusBook K
  let B := A.prod (ideals K)
  have hB := Listed.read B Idx.right
  refine Row.first (r := fun n k => Reads n (B.read k).1 (B.read k).2)
    (b := fun _ k => f (B.read k).1 (B.read k).2)
    (hRead .left (hA hB.fst) hB.snd) (hRow (hA hB.fst) hB.snd)
    (fun n _ h _ => (hw n _ _ h).symm) ?_
  intro n hn
  apply hz
  rintro ⟨m,I,h⟩
  obtain ⟨k,hk⟩ := B.onto (m,I)
  apply hn k
  rw [hk]
  exact h

end TorsionFields.Combined
