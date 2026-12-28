import Hilbert12

/-! A calculus for the analytic syntax of the combined problem. A row is an expression
with one bound natural index and no free complex coordinates. The constructions here
neither add function symbols nor change the semantics of infinite sums and products. -/
noncomputable section
namespace TorsionFields.Combined
open Hilbert12 Hilbert12.AnalyticExpression
open scoped Classical

/-- A single expression for all entries of a sequence. -/
def Row (f : ℕ → ℂ) : Prop :=
  ∃ e : AnalyticExpression 0 1, ∀ n, Evaluates Fin.elim0 e ![n] (f n)

def Idx (i : ℕ → ℕ) : Prop := Row (fun n => (i n : ℂ))

def Test (p : ℕ → Prop) : Prop := Row (fun n => if p n then 1 else 0)

def Scalar {K : Type} [Field K] [Algebra K ℂ] (x : ℕ → K) : Prop :=
  Row (fun n => algebraMap K ℂ (x n))

variable {f g : ℕ → ℂ} {i j : ℕ → ℕ} {p q : ℕ → Prop}

lemma Row.congr (h : Row f) (he : ∀ n, f n = g n) : Row g := funext he ▸ h

lemma Row.rat (a : ℚ) : Row (fun _ => (a : ℂ)) :=
  ⟨.rational a, fun n => .rational a ![n]⟩

lemma Row.zero : Row (fun _ => 0) := by simpa using Row.rat 0
lemma Row.one : Row (fun _ => 1) := by simpa using Row.rat 1

lemma Row.alg {a : ℂ} (ha : IsAlgebraic ℚ a) : Row (fun _ => a) := by
  obtain ⟨c,hc⟩ := CM.algebraicConstant_of_isAlgebraic ha
  exact ⟨.algebraic c, fun _ => .algebraic hc⟩

lemma Row.pi : Row (fun _ => (Real.pi : ℂ)) :=
  ⟨piExpression, fun n => evaluates_piExpression _ ![n]⟩

lemma Row.I : Row (fun _ => Complex.I) :=
  ⟨.algebraic imaginaryUnitConstant, fun _ => .algebraic imaginaryUnitConstant_isolatedRoot⟩

lemma Row.add (hf : Row f) (hg : Row g) : Row (fun n => f n + g n) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨.add a b, fun n => .add (ha n) (hb n)⟩

lemma Row.neg (hf : Row f) : Row (fun n => -f n) := by
  obtain ⟨a,ha⟩ := hf
  exact ⟨.neg a, fun n => .neg (ha n)⟩

lemma Row.sub (hf : Row f) (hg : Row g) : Row (fun n => f n - g n) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma Row.mul (hf : Row f) (hg : Row g) : Row (fun n => f n * g n) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨.mul a b, fun n => .mul (ha n) (hb n)⟩

lemma Row.inv (hf : Row f) (hu : ∀ n, f n ≠ 0) : Row (fun n => (f n)⁻¹) := by
  obtain ⟨a,ha⟩ := hf
  exact ⟨.inv a, fun n => .inv (ha n) (hu n)⟩

lemma Row.div (hf : Row f) (hg : Row g) (hu : ∀ n, g n ≠ 0) : Row (fun n => f n / g n) := by
  simpa only [div_eq_mul_inv] using hf.mul (hg.inv hu)

lemma Row.exp (hf : Row f) : Row (fun n => Complex.exp (f n)) := by
  obtain ⟨a,ha⟩ := hf
  exact ⟨boundExp (a.reindex Fin.succ), fun n => evaluates_boundExp fun m =>
    (ha n).reindex_of_eq _ _ (by funext; rfl)⟩

lemma Row.eq (hf : Row f) (hg : Row g) (af : ∀ n, IsAlgebraic ℚ (f n))
    (ag : ∀ n, IsAlgebraic ℚ (g n)) : Test (fun n => f n = g n) := by
  obtain ⟨e,he⟩ := hf.sub hg
  obtain ⟨a,ha⟩ := exists_algebraicZeroGate e
  exact ⟨a, fun n => by simpa only [sub_eq_zero] using ha _ _ _ (he n) ((af n).sub (ag n))⟩

lemma Idx.row (hi : Idx i) : Row (fun n => (i n : ℂ)) := hi
lemma Test.row (hp : Test p) : Row (fun n => if p n then 1 else 0) := hp

lemma Idx.id : Idx (fun n => n) :=
  ⟨.index (.variable 0), fun n => .index (.variable 0) ![n]⟩

lemma Idx.const (k : ℕ) : Idx (fun _ => k) :=
  ⟨.index (.numeral k), fun n => .index (.numeral k) ![n]⟩

lemma Idx.prim {u : ℕ → ℕ} (h : Primrec u) : Idx u := by
  have hu : Primrec (fun n : ℕ => u n.unpair.1) := h.comp (Primrec.fst.comp Primrec.unpair)
  obtain ⟨e,he⟩ := NaturalFormula.exists_computable_tuple_nat_expression 0 1 _
    (Nat.Partrec.of_primrec (Primrec.nat_iff.mp hu))
  refine ⟨e, fun n => ?_⟩
  have ht : NaturalFormula.tupleCode (![n] : Fin 1 → ℕ) = Nat.pair n 0 := rfl
  simpa only [ht, Nat.unpair_pair] using he Fin.elim0 ![n]

lemma Idx.left : Idx (fun n => n.unpair.1) := .prim (Primrec.fst.comp Primrec.unpair)
lemma Idx.right : Idx (fun n => n.unpair.2) := .prim (Primrec.snd.comp Primrec.unpair)

/-- A summation index can be replaced by a computed integer: exactly one term survives. -/
theorem selectIndex {k : ℕ} (e : AnalyticExpression 0 k)
    (body : AnalyticExpression 0 (k+1)) :
    ∃ a : AnalyticExpression 0 k, ∀ (s : Fin k → ℕ) (i : ℕ) (b : ℕ → ℂ),
      Evaluates Fin.elim0 e s (i:ℂ) →
      (∀ j, Evaluates Fin.elim0 body (Fin.cons j s) (b j)) →
      Evaluates Fin.elim0 a s (b i) := by
  obtain ⟨gate,hgate⟩ := exists_algebraicZeroGate (.add (.index (.variable 0))
    (.neg (e.reindex Fin.succ)))
  refine ⟨.series (.mul gate body), fun s i b hi hb => ?_⟩
  refine .series (values := fun j => if j = i then b j else 0) (fun j => ?_) ?_
  · have hd : Evaluates Fin.elim0 _ (Fin.cons j s) ((j:ℂ) + -(i:ℂ)) :=
      Evaluates.add (Evaluates.index (.variable 0) (Fin.cons j s))
        (Evaluates.neg (hi.reindex_of_eq Fin.succ _ (by funext; rfl)))
    have he := hgate _ _ _ hd ((isAlgebraic_natCast j).add (isAlgebraic_natCast i).neg)
    simpa only [← sub_eq_add_neg, sub_eq_zero, Nat.cast_inj, ite_mul, one_mul, zero_mul] using
      Evaluates.mul he (hb j)
  · convert hasSum_ite_eq i (b i) using 1
    funext j
    split <;> simp_all only

lemma Row.comp (hf : Row f) (hi : Idx i) : Row (fun n => f (i n)) := by
  obtain ⟨e,he⟩ := hi
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := selectIndex e (a.reindex (fun _ => 0))
  refine ⟨b, fun n => hb _ _ f (he n) (fun j => (ha j).reindex_of_eq _ _ ?_)⟩
  funext k
  fin_cases k
  rfl

lemma Idx.comp (hi : Idx i) (hj : Idx j) : Idx (fun n => i (j n)) := hi.row.comp hj
lemma Test.comp (hp : Test p) (hi : Idx i) : Test (fun n => p (i n)) := hp.row.comp hi

lemma Row.pow (hf : Row f) (hi : Idx i) : Row (fun n => f n ^ i n) := by
  obtain ⟨e,he⟩ := hi
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := selectIndex e (.pow (a.reindex Fin.succ) (.variable 0))
  exact ⟨b, fun n => hb _ _ (fun j => f n ^ j) (he n) (fun j =>
    Evaluates.pow (.variable 0) ((ha n).reindex_of_eq _ _ (by funext; rfl)))⟩

/-- Repack the fresh bound variable and the old index in a single row. -/
private theorem paired {b : ℕ → ℕ → ℂ} (h : Row (fun n => b n.unpair.1 n.unpair.2)) :
    ∃ a : AnalyticExpression 0 2, ∀ n j, Evaluates Fin.elim0 a (Fin.cons j ![n]) (b n j) := by
  obtain ⟨e,he⟩ := h
  have hp : Primrec (fun n : ℕ => Nat.pair n.unpair.2.unpair.1 n.unpair.1) :=
    Primrec₂.natPair.comp ((Primrec.fst.comp Primrec.unpair).comp (Primrec.snd.comp Primrec.unpair))
      (Primrec.fst.comp Primrec.unpair)
  obtain ⟨idx,hidx⟩ := NaturalFormula.exists_computable_tuple_nat_expression 0 2 _
    (Nat.Partrec.of_primrec (Primrec.nat_iff.mp hp))
  obtain ⟨a,ha⟩ := selectIndex idx (e.reindex (fun _ => 0))
  refine ⟨a, fun n j => ?_⟩
  have ht : NaturalFormula.tupleCode (Fin.cons j (![n] : Fin 1 → ℕ)) = Nat.pair j (Nat.pair n 0) := rfl
  have hh := ha (Fin.cons j ![n]) (Nat.pair n j) (fun k => b k.unpair.1 k.unpair.2)
    (by simpa only [ht, Nat.unpair_pair] using hidx Fin.elim0 (Fin.cons j ![n]))
    (fun k => (he k).reindex_of_eq _ _ (by funext a; fin_cases a; rfl))
  simpa only [Nat.unpair_pair] using hh

lemma Row.sum {b : ℕ → ℕ → ℂ} (h : Row (fun n => b n.unpair.1 n.unpair.2))
    (hs : ∀ n, HasSum (b n) (f n)) : Row f := by
  obtain ⟨a,ha⟩ := paired (b := b) h
  exact ⟨.series a, fun n => .series (ha n) (hs n)⟩

lemma Row.prod {b : ℕ → ℕ → ℂ} (h : Row (fun n => b n.unpair.1 n.unpair.2))
    (hs : ∀ n, HasProd (b n) (f n)) : Row f := by
  obtain ⟨a,ha⟩ := paired (b := b) h
  exact ⟨.product a, fun n => .product (ha n) (hs n)⟩

end TorsionFields.Combined
