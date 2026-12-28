import Research.Combined.PolynomialBook
import Research.Combined.Reachability
import Research.Combined.IdealBook
import Research.Combined.IdealPrimeGraph
import Research.Combined.Transitions

namespace TorsionFields.Combined
open NumberField Hilbert12 Polynomial

variable {K : Type} [Field K] [NumberField K]

/-- Equality of nodes needs equality of the polynomials, not just of their values at `z`. -/
private lemma Listed.poly_eq {f g : ℕ → K[X]} (hf : Listed (polys K) f)
    (hg : Listed (polys K) g) : Test (fun n => f n = g n) := by
  let : Algebra K ℂ := (Classical.arbitrary (K →+* ℂ)).toAlgebra
  have hx := (Listed.read (scalars K) Idx.right).scalar.row
  refine (Test.allBook (scalars K) (p := fun n x =>
    Polynomial.aeval (algebraMap K ℂ x) (f n) = Polynomial.aeval (algebraMap K ℂ x) (g n))
    (((hf.comp .left).aeval hx).eq ((hg.comp .left).aeval hx)
      (fun _ => isAlgebraic_aeval _ (Scalar.alg _))
      (fun _ => isAlgebraic_aeval _ (Scalar.alg _)))).congr fun n => ?_
  constructor
  · intro h
    apply Polynomial.funext
    intro x
    apply (algebraMap K ℂ).injective
    simpa only [aeval_algebraMap_apply_eq_algebraMap_eval] using h x
  · intro e x
    rw [e]

private lemma Listed.node_eq {u w : ℕ → Node K}
    (hu : Listed ((ideals K).prod (polys K)) u) (hw : Listed ((ideals K).prod (polys K)) w) :
    Test (fun n => u n = w n) :=
  ((hu.fst.ideal_eq hw.fst).and (hu.snd.poly_eq hw.snd)).congr fun _ => Prod.ext_iff.symm

variable [Algebra K ℂ]

private lemma Test.smallAt {P : ℕ → Ideal (𝓞 K)} {d : ℕ → ℂ}
    (hP : Listed (ideals K) P) (hd : Row d) (ad : ∀ n, IsAlgebraic ℚ (d n)) :
    Test (fun n => SmallAt (P n) (d n)) := by
  unfold SmallAt
  apply Test.allBook (intPolys K)
  have hf := Listed.read (intPolys K) Idx.right
  exact ((hf.eval₂ (hd.comp .left)).eq .zero (fun _ => isAlgebraic_eval₂ _ (ad _))
    (fun _ => isAlgebraic_zero)).imp (hf.coeff_zero.ideal_mem (hP.comp .left))

variable {m : ℕ → Modulus K} {z y : ℕ → ℂ} {I : ℕ → Ideal (𝓞 K)}
    (same : ∀ {m : ℕ → Modulus K} {I J : ℕ → Ideal (𝓞 K)}, ModSeq m →
      Listed (ideals K) I → Listed (ideals K) J → Test (fun n => SameRay (m n) (I n) (J n)))

include same

private lemma Test.step {B : ℕ → ℕ} {u w : ℕ → Node K}
    (hm : ModSeq m) (hz : Row z) (az : ∀ n, IsAlgebraic ℚ (z n)) (hB : Idx B)
    (hu : Listed ((ideals K).prod (polys K)) u) (hw : Listed ((ideals K).prod (polys K)) w) :
    Test (fun n => Step (m n) (z n) (B n) (u n) (w n)) := by
  have xu := hu.snd.aeval hz
  have xw := hw.snd.aeval hz
  have au (n) := isAlgebraic_aeval (u n).2 (az n)
  have aw (n) := isAlgebraic_aeval (w n).2 (az n)
  unfold Step
  refine (Test.rootOf hz xu az au).and ((Test.rootOf hz xw az aw).and ?_)
  suffices Test (fun n => ∃ P : Ideal (𝓞 K), P ∈ PrimeTo (m n) ∧
      ∃ q : ℕ, (q = P.absNorm ∧ q.Prime) ∧ B n < q ∧ SameRay (m n) (P * (u n).1) (w n).1 ∧
        SmallAt P (aeval (z n) (w n).2 - (aeval (z n) (u n).2) ^ q)) by
    refine this.congr fun n => ?_
    constructor
    · rintro ⟨P, hP, q, ⟨rfl, hq⟩, h⟩
      exact ⟨⟨P, hP⟩, hq, h⟩
    · rintro ⟨P, hq, h⟩
      exact ⟨P.val, P.property, _, ⟨rfl, hq⟩, h⟩
  apply Test.exBook (ideals K)
  have hP := Listed.read (ideals K) Idx.right
  apply (Test.primeTo (hm.comp .left) hP).and
  apply Test.ex
  have hi := Idx.left.comp .left
  have hp := hP.comp .left
  apply (prime_norm_test _ _ Idx.right (fun _ _ hj hx => hx.ideal_mem (hp.comp hj))).and
  apply ((hB.comp hi).lt .right).and
  apply (same (hm.comp hi) (hp.ideal_mul (hu.fst.comp hi)) (hw.fst.comp hi)).and
  exact Test.smallAt hp ((xw.comp hi).sub ((xu.comp hi).pow .right))
    (fun _ => (aw _).sub ((au _).pow _))

lemma Test.hit (hm : ModSeq m) (hz : Row z) (az : ∀ n, IsAlgebraic ℚ (z n))
    (hI : Listed (ideals K) I) (hy : Row y) (ay : ∀ n, IsAlgebraic ℚ (y n)) :
    Test (fun n => Hit (m n) (z n) (I n) (y n)) := by
  unfold Hit
  apply Test.all
  apply Test.exBook ((ideals K).prod (polys K))
  have hi := Idx.left.comp .left
  have hB := Idx.right.comp .left
  have hw := Listed.read ((ideals K).prod (polys K)) Idx.right
  refine Test.and ?_ ((same (hm.comp hi) hw.fst (hI.comp hi)).and
    ((hw.snd.aeval (hz.comp hi)).eq (hy.comp hi) (fun _ => isAlgebraic_aeval _ (az _))
      (fun _ => ay _)))
  refine Test.reflTransGen (R := fun n => Step (m n.unpair.1.unpair.1) (z n.unpair.1.unpair.1)
    n.unpair.1.unpair.2) (.const _ (1, X)) hw (fun _ _ => Listed.node_eq) ?_
  intro i u w hj hu hv
  exact Test.step same (hm.comp (hi.comp hj)) (hz.comp (hi.comp hj)) (fun _ => az _)
    (hB.comp hj) hu hv

end TorsionFields.Combined
