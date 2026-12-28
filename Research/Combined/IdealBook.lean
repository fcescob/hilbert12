import Research.Combined.GroundBooks

/-! Ideal arithmetic on the two-generator books. Membership uses two integral
coefficients, and products use the four pairwise products of generators. -/
noncomputable section
namespace TorsionFields.Combined
open NumberField Hilbert12 Atlas.PointAssembly

variable {K : Type} [Field K] [NumberField K]

section Fractional
variable {I J : ℕ → Fractional K}

private lemma listedImage {α β : Type} {A : Book α} {x : ℕ → α} {f : α → β}
    {hf : Function.Surjective f} (h : Listed A x) :
    Listed (A.image f hf) (fun n => f (x n)) := by
  obtain ⟨i,hi,e⟩ := h
  exact ⟨i,hi,fun n => congrArg f (e n)⟩

private lemma listedPair [Algebra K ℂ] {x y : ℕ → K} (hx : Scalar x) (hy : Scalar y) :
    Listed (fractions K) (fun n => scalarPairIdeal (x n) (y n)) := by
  unfold fractions
  exact listedImage (A := (scalars K).prod (scalars K)) (x := fun n => (x n,y n))
    (f := fun p : K × K => scalarPairIdeal p.1 p.2) (hx.listed.pair hy.listed)

lemma Listed.fraction_mem [Algebra K ℂ] {x : ℕ → K} (hx : Scalar x)
    (hi : Listed (fractions K) I) : Test (fun n => x n ∈ I n) := by
  obtain ⟨p,hp,e⟩ := hi.lift
  have hc := Listed.read ((integers K).prod (integers K)) Idx.right
  refine (Test.exBook ((integers K).prod (integers K))
    (p := fun n a => (a.1 : K) * (p n).1 + (a.2 : K) * (p n).2 = x n)
    (((hc.fst.integer.mul (hp.fst.scalar.comp .left)).add
      (hc.snd.integer.mul (hp.snd.scalar.comp .left))).eq (hx.comp .left))).congr fun n => ?_
  rw [← e n]
  simp only [scalarPairIdeal, FractionalIdeal.mem_add, FractionalIdeal.mem_spanSingleton]
  constructor
  · rintro ⟨⟨a,b⟩,h⟩
    exact ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,h⟩
  · rintro ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,h⟩
    exact ⟨(a,b),h⟩

private lemma Listed.fraction_le (hi : Listed (fractions K) I) (hj : Listed (fractions K) J) :
    Test (fun n => I n ≤ J n) := by
  let : Algebra K ℂ := (Classical.arbitrary (K →+* ℂ)).toAlgebra
  obtain ⟨p,hp,e⟩ := hi.lift
  refine ((hj.fraction_mem hp.fst.scalar).and (hj.fraction_mem hp.snd.scalar)).congr fun n => ?_
  rw [← e n, scalarPairIdeal_le_iff_generators]

lemma Listed.fraction_eq (hi : Listed (fractions K) I) (hj : Listed (fractions K) J) :
    Test (fun n => I n = J n) :=
  ((hi.fraction_le hj).and (hj.fraction_le hi)).congr fun _ => le_antisymm_iff.symm

/-- The sum is determined by its upper bounds, so no change-of-generators
algorithm is needed when combining two pairs. -/
private lemma Listed.fraction_add (hi : Listed (fractions K) I) (hj : Listed (fractions K) J) :
    Listed (fractions K) (fun n => I n + J n) := by
  apply Listed.of_test
  have hr := Listed.read (fractions K) Idx.right
  refine (Test.allBook (fractions K) (p := fun n L => (fractions K).read n.unpair.2 ≤ L ↔
    I n.unpair.1 ≤ L ∧ J n.unpair.1 ≤ L) ?_).congr fun n => ?_
  · have hl := Idx.left.comp .left
    exact ((hr.comp .left).fraction_le hr).iff
      (((hi.comp hl).fraction_le hr).and ((hj.comp hl).fraction_le hr))
  · simp only [← sup_le_iff, FractionalIdeal.sup_eq_add]
    constructor
    · intro h
      exact le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl)
    · intro h L
      rw [h]

lemma Listed.fraction_mul (hi : Listed (fractions K) I) (hj : Listed (fractions K) J) :
    Listed (fractions K) (fun n => I n * J n) := by
  let : Algebra K ℂ := (Classical.arbitrary (K →+* ℂ)).toAlgebra
  obtain ⟨p,hp,ep⟩ := hi.lift
  obtain ⟨q,hq,eq⟩ := hj.lift
  have row (x : ℕ → K) (hx : Scalar x) :=
    listedPair (hx.mul hq.fst.scalar) (hx.mul hq.snd.scalar)
  refine ((row _ hp.fst.scalar).fraction_add (row _ hp.snd.scalar)).congr fun n => ?_
  rw [← ep n, ← eq n]
  simp only [scalarPairIdeal, add_mul]
  simp only [mul_add, FractionalIdeal.spanSingleton_mul_spanSingleton]

end Fractional

variable {I J : ℕ → Ideal (𝓞 K)}

lemma Listed.as_fraction (hi : Listed (ideals K) I) :
    Listed (fractions K) (fun n => (I n : Fractional K)) := by
  let : Algebra K ℂ := (Classical.arbitrary (K →+* ℂ)).toAlgebra
  obtain ⟨p,hp,e⟩ := hi.lift
  refine (listedPair hp.fst.integer hp.snd.integer).congr fun n => ?_
  rw [← e n, Ideal.span_insert, FractionalIdeal.coeIdeal_sup,
    FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.coeIdeal_span_singleton]
  rfl

lemma Listed.ideal_mem {x : ℕ → 𝓞 K} (hx : Listed (integers K) x) (hi : Listed (ideals K) I) :
    Test (fun n => x n ∈ I n) := by
  let : Algebra K ℂ := (Classical.arbitrary (K →+* ℂ)).toAlgebra
  refine (hi.as_fraction.fraction_mem hx.integer).congr fun n => ?_
  rw [FractionalIdeal.mem_coeIdeal]
  exact ⟨fun ⟨y,hy,e⟩ => RingOfIntegers.coe_injective e ▸ hy,fun h => ⟨x n,h,rfl⟩⟩

lemma Listed.ideal_eq (hi : Listed (ideals K) I) (hj : Listed (ideals K) J) :
    Test (fun n => I n = J n) :=
  (hi.as_fraction.fraction_eq hj.as_fraction).congr fun _ => FractionalIdeal.coeIdeal_inj

lemma Listed.ideal_mul (hi : Listed (ideals K) I) (hj : Listed (ideals K) J) :
    Listed (ideals K) (fun n => I n * J n) := by
  apply Listed.of_test
  have h := hi.as_fraction.fraction_mul hj.as_fraction
  refine ((Listed.read (ideals K) Idx.right).as_fraction.fraction_eq (h.comp .left)).congr
    fun n => ?_
  rw [← FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_inj]

lemma Test.primeTo {m : ℕ → Modulus K} (hm : ModSeq m) (hi : Listed (ideals K) I) :
    Test (fun n => I n ∈ PrimeTo (m n)) := by
  have hn := (hi.ideal_eq (.const _ ⊥)).not
  have hs := (hi.as_fraction.fraction_add hm.finite.as_fraction).fraction_eq
    (Listed.const (ideals K) ⊤).as_fraction
  refine (hn.and hs).congr fun n => ?_
  rw [mem_primeTo_iff, ← FractionalIdeal.coeIdeal_sup, FractionalIdeal.coeIdeal_inj]

end TorsionFields.Combined
