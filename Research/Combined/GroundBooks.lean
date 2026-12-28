import Research.Combined.Book
import Research.Combined.Transitions

/-! Countable ground-field sorts for the analytic constructor. The only constants in
the scalar rows are the elements of a rational basis of the given number field. -/
noncomputable section
namespace TorsionFields.Combined
open NumberField Hilbert12 FixedBasisArithmetic Atlas.PointAssembly
open scoped Classical

section Books
variable (K : Type) [Field K] [NumberField K]

def fieldBasis := (exists_matchedIntegralBasis K).choose
def intBasis := (exists_matchedIntegralBasis K).choose_spec.choose
lemma bases_match (i : Fin (Module.finrank ℚ K)) :
    fieldBasis K i = algebraMap (𝓞 K) K (intBasis K i) :=
  (exists_matchedIntegralBasis K).choose_spec.choose_spec i

def scalars : Book K := ⟨_,enumerate_surjective (fieldBasis K)⟩
def integers : Book (𝓞 K) := ⟨_,integralValue_surjective (intBasis K)⟩

def ideals : Book (Ideal (𝓞 K)) := ((integers K).prod (integers K)).image
    (fun p => Ideal.span {p.1,p.2}) (by
  intro I
  by_cases e : I = ⊥
  · exact ⟨(0,0),by simp [e]⟩
  obtain ⟨x,hx,h⟩ := Submodule.exists_mem_ne_zero_of_ne_bot e
  obtain ⟨y,hy⟩ := IsDedekindDomain.exists_eq_span_pair hx h
  exact ⟨(x,y),hy.symm⟩)

def fractions : Book (Fractional K) := ((scalars K).prod (scalars K)).image
    (fun p => scalarPairIdeal p.1 p.2) (by
  intro I
  obtain ⟨x,y,h⟩ := exists_scalarPairIdeal I
  exact ⟨(x,y),h⟩)

/-- The arithmetic signed-ray point model reads the same five scalars as the row. -/
def record (n : ℕ) : Fin 5 → K := recordValue (fieldBasis K) n

end Books

variable {K : Type} [Field K] [NumberField K]

structure ModSeq (m : ℕ → Modulus K) : Prop where
  finite : Listed (ideals K) (fun n => (m n).finite)
  real : ∀ v, Test (fun n => v ∈ (m n).realPlaces)

lemma ModSeq.comp {m : ℕ → Modulus K} {i} (h : ModSeq m) (hi : Idx i) :
    ModSeq (fun n => m (i n)) := ⟨h.finite.comp hi,fun v => (h.real v).comp hi⟩

variable [Algebra K ℂ] {a b : ℕ → K} {j : ℕ → ℕ}

omit [NumberField K] in
lemma Scalar.row (h : Scalar a) : Row (fun n => algebraMap K ℂ (a n)) := h
lemma Scalar.alg (x : K) : IsAlgebraic ℚ (algebraMap K ℂ x) :=
  (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).algebraMap

lemma Scalar.const (x : K) : Scalar (fun _ => x) := Row.alg (alg x)
omit [NumberField K] in
lemma Scalar.comp (h : Scalar a) (hj : Idx j) : Scalar (fun n => a (j n)) := h.row.comp hj
omit [NumberField K] in
lemma Scalar.add (ha : Scalar a) (hb : Scalar b) : Scalar (fun i => a i + b i) :=
  (ha.row.add hb.row).congr fun _ => (map_add _ _ _).symm
omit [NumberField K] in
lemma Scalar.sub (ha : Scalar a) (hb : Scalar b) : Scalar (fun i => a i - b i) :=
  (ha.row.sub hb.row).congr fun _ => (map_sub _ _ _).symm
omit [NumberField K] in
lemma Scalar.mul (ha : Scalar a) (hb : Scalar b) : Scalar (fun i => a i * b i) :=
  (ha.row.mul hb.row).congr fun _ => (map_mul _ _ _).symm
lemma Scalar.inv (ha : Scalar a) : Scalar (fun i => (a i)⁻¹) :=
  (ha.row.inv₀ (fun _ => alg _)).congr fun _ => (map_inv₀ _ _).symm
lemma Scalar.eq (ha : Scalar a) (hb : Scalar b) : Test (fun n => a n = b n) :=
  (ha.row.eq hb.row (fun _ => alg _) (fun _ => alg _)).congr
    fun _ => (algebraMap K ℂ).injective.eq_iff

lemma Listed.scalar (h : Listed (scalars K) a) : Scalar a := by
  obtain ⟨i,hi,e⟩ := h
  obtain ⟨f,hf⟩ := exists_basisEnumeration_expression (fieldBasis K) 0
  have hrow : Row (fun n => algebraMap K ℂ ((scalars K).read n)) := ⟨f,hf _⟩
  exact (hrow.comp hi).congr (fun n => congrArg (algebraMap K ℂ) (e n))

lemma Listed.integer {x : ℕ → 𝓞 K} (h : Listed (integers K) x) :
    Scalar (fun n => (x n : K)) := by
  obtain ⟨i,hi,e⟩ := h
  apply Listed.scalar
  refine ⟨_,(Idx.prim (encodedIntegral_primrec (Module.finrank ℚ K))).comp hi, fun n => ?_⟩
  exact (enumerate_encodedIntegral _ _ (bases_match K) (i n)).trans (congrArg (algebraMap (𝓞 K) K) (e n))

lemma Scalar.listed (ha : Scalar a) : Listed (scalars K) a :=
  Listed.of_test _ (((Listed.read (scalars K) Idx.right).scalar).eq (ha.comp .left))

lemma Scalar.to_integer {x : ℕ → 𝓞 K} (h : Scalar (fun n => (x n : K))) : Listed (integers K) x := by
  apply Listed.of_test
  exact (((Listed.read (integers K) Idx.right).integer).eq (h.comp .left)).congr fun _ =>
    NumberField.RingOfIntegers.ext_iff.symm

lemma Scalar.positive (ha : Scalar a) (v : K →+* ℝ) : Test (fun n => 0 < v (a n)) := by
  obtain ⟨i,hi,h⟩ := ha.listed
  obtain ⟨p,_,hp,_,he,_⟩ := exists_realEmbedding_signedCheckers (fieldBasis K) v
  have hb : Primrec₂ (fun u w => bif p u w then (1:ℕ) else 0) :=
    Primrec₂.mk (Primrec.cond (hp.comp Primrec.fst Primrec.snd) (Primrec.const 1) (Primrec.const 0))
  have t := (Idx.map₂ hb (hi.comp .left) .right).eq (.const 1)
  refine (Test.ex (r := fun n w => (bif p (i n) w then (1:ℕ) else 0) = 1) t).congr fun n => ?_
  rw [← h n]
  refine Iff.trans ?_ (he (i n))
  exact exists_congr fun w => by cases p (i n) w <;> simp

lemma Scalar.record (i : Fin 5) : Scalar (fun n => Combined.record K n i) :=
  Listed.scalar (Listed.read (scalars K) (Idx.prim (Primrec.nat_iff.mpr (recordRow_primrec i.val))))

end TorsionFields.Combined
