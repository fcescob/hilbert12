import Research.Combined.Marks
import Research.Combined.IdealBook

noncomputable section
namespace TorsionFields.Combined
open NumberField Hilbert12 Atlas.PointAssembly ArithmeticFormula
open scoped nonZeroDivisors

variable {K : Type} [Field K] [NumberField K]

private lemma matches_iff (m : Modulus K) (J : Fractional K) (I : Ideal (𝓞 K)) :
    Matches m J I ↔ I ∈ PrimeTo m ∧ ∃ x : K, RayCongruentOne m x ∧
      (I : Fractional K) * FractionalIdeal.spanSingleton (𝓞 K)⁰ x = J := by
  constructor
  · rintro ⟨b, rfl, a, rfl, h⟩
    exact ⟨a.property, (rayClass_eq_iff_principal_multiplier m
      (integralToFractional m a) b).mp h.symm⟩
  · rintro ⟨hI, x, hx, rfl⟩
    let a : PrimeTo m := ⟨I, hI⟩
    obtain ⟨b, hb⟩ := fractionalAway_mul_spanSingleton_ray (integralToFractional m a) hx
    exact ⟨b, hb, a, rfl, ((rayClass_eq_iff_principal_multiplier m
      (integralToFractional m a) b).mpr ⟨x, hx, hb.symm⟩).symm⟩

variable {m : ℕ → Modulus K} {I J : ℕ → Ideal (𝓞 K)}

private lemma testRayCongruentOne [Algebra K ℂ] {a : ℕ → K} (hm : ModSeq m) (ha : Scalar a) :
    Test (fun n => RayCongruentOne (m n) (a n)) := by
  let A := (integers K).prod ((integers K).prod (integers K))
  have hs := Test.allFinite (p := fun n (v : K →+* ℝ) => v ∈ (m n).realPlaces → 0 < v (a n))
    (fun v => (hm.real v).imp (ha.positive v))
  refine ((Test.exBook A (p := fun n w => w.1 ≠ 0 ∧ w.2.1 ≠ 0 ∧
    a n * (w.2.1 : K) = (w.1 : K) ∧ w.1 - w.2.1 ∈ (m n).finite ∧
    w.2.1 * w.2.2 - 1 ∈ (m n).finite) ?_).and hs).congr fun n => ?_
  · have hw := Listed.read A Idx.right
    have hx := hw.fst.integer
    have hy := hw.snd.fst.integer
    have ht := hw.snd.snd.integer
    have hxy : Listed (integers K) (fun n => (A.read n.unpair.2).1 - (A.read n.unpair.2).2.1) :=
      Scalar.to_integer (hx.sub hy)
    have hyt : Listed (integers K) (fun n =>
        (A.read n.unpair.2).2.1 * (A.read n.unpair.2).2.2 - 1) :=
      Scalar.to_integer ((hy.mul ht).sub (.const 1))
    have hf := hm.finite.comp .left
    exact (((hx.eq (.const 0)).not.congr fun _ => RingOfIntegers.coe_ne_zero_iff).and
      (((hy.eq (.const 0)).not.congr fun _ => RingOfIntegers.coe_ne_zero_iff).and
        ((((ha.comp .left).mul hy).eq hx).and ((hxy.ideal_mem hf).and (hyt.ideal_mem hf)))))
  · refine and_congr_left' ?_
    constructor
    · rintro ⟨⟨x, y, t⟩, hx, hy, h, hxy, hyt⟩
      have ht : Ideal.Quotient.mk (m n).finite y * Ideal.Quotient.mk (m n).finite t = 1 := by
        rw [← map_mul, ← map_one (Ideal.Quotient.mk (m n).finite)]
        exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr hyt
      exact ⟨x, y, hx, hy, (eq_div_iff (RingOfIntegers.coe_ne_zero_iff.mpr hy)).mpr h,
        isUnit_iff_exists_inv.mpr ⟨_, ht⟩, hxy⟩
    · rintro ⟨x, y, hx, hy, h, hu, hxy⟩
      obtain ⟨t, ht⟩ := hu.exists_right_inv
      obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective t
      refine ⟨(x, y, t), hx, hy, (eq_div_iff (RingOfIntegers.coe_ne_zero_iff.mpr hy)).mp h, hxy, ?_⟩
      apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp
      simpa only [map_mul, map_one] using ht

private lemma listedScalarPair {x y : ℕ → K} (hx : Listed (scalars K) x)
    (hy : Listed (scalars K) y) :
    Listed (fractions K) (fun n => scalarPairIdeal (x n) (y n)) := by
  have image {α β : Type} {A : Book α} {z : ℕ → α} (f : α → β)
      {hf : Function.Surjective f} (hz : Listed A z) :
      Listed (A.image f hf) (fun n => f (z n)) := by
    obtain ⟨i, hi, h⟩ := hz
    exact ⟨i, hi, fun n => congrArg f (h n)⟩
  unfold fractions
  exact image (z := fun n => (x n, y n)) (fun p : K × K => scalarPairIdeal p.1 p.2)
    (hx.pair hy)

private lemma testMatches {L : ℕ → Fractional K} (hm : ModSeq m)
    (hI : Listed (ideals K) I) (hL : Listed (fractions K) L) :
    Test (fun n => Matches (m n) (L n) (I n)) := by
  let : Algebra K ℂ := (Classical.arbitrary (K →+* ℂ)).toAlgebra
  have hx := Listed.read (scalars K) Idx.right
  have hp : Listed (fractions K) (fun n =>
      FractionalIdeal.spanSingleton (𝓞 K)⁰ ((scalars K).read n.unpair.2)) :=
    (listedScalarPair hx (.const _ 0)).congr fun _ => by simp [scalarPairIdeal]
  have he := ((hI.as_fraction.comp .left).fraction_mul hp).fraction_eq (hL.comp .left)
  exact ((Test.primeTo hm hI).and (Test.exBook (scalars K) (p := fun n x =>
    RayCongruentOne (m n) x ∧ (I n : Fractional K) * FractionalIdeal.spanSingleton (𝓞 K)⁰ x = L n)
    ((testRayCongruentOne (hm.comp .left) hx.scalar).and he))).congr fun _ =>
      (matches_iff _ _ _).symm

lemma Test.sameRay (hm : ModSeq m) (hI : Listed (ideals K) I) (hJ : Listed (ideals K) J) :
    Test (fun n => SameRay (m n) (I n) (J n)) := by
  refine ((Test.primeTo hm hJ).and (testMatches hm hI hJ.as_fraction)).congr fun n => ?_
  constructor
  · rintro ⟨h, b, hb, a, ha, e⟩
    let c : PrimeTo (m n) := ⟨J n, h⟩
    have he : b = integralToFractional (m n) c := Subtype.ext (Units.ext hb)
    rw [he] at e
    exact ⟨a, c, ha, rfl, e.symm⟩
  · rintro ⟨a, b, ha, hb, e⟩
    exact ⟨hb ▸ b.property, integralToFractional (m n) b,
      congrArg (fun L : Ideal (𝓞 K) => (L : Fractional K)) hb, a, ha, e.symm⟩

lemma Test.reads {i : ℕ → ℕ} (hi : Idx i) (hm : ModSeq m) (hI : Listed (ideals K) I) :
    Test (fun n => Reads (i n) (m n) (I n)) := by
  let : Algebra K ℂ := (Classical.arbitrary (K →+* ℂ)).toAlgebra
  have hr (k : Fin 5) := (Scalar.record (K := K) k).comp hi
  have hp (j k : Fin 5) := listedScalarPair (hr j).listed (hr k).listed
  have hs := Test.allFinite (p := fun n (v : K →+* ℝ) =>
    0 < v (record K (i n) 4) ↔ v ∈ (m n).realPlaces) fun v =>
      ((hr 4).positive v).iff (hm.real v)
  exact ((hp 2 3).fraction_eq hm.finite.as_fraction).and (hs.and (testMatches hm hI (hp 0 1)))

end TorsionFields.Combined
