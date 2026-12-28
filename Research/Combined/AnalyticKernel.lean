import Research.Combined.GridBlock
import Research.Combined.GridSum
import Research.Combined.GridOuter
import Research.Combined.MarkPacking
import Research.Combined.StepTest
import Research.Combined.SignedTest
import Research.Combined.MeanRow
import Research.Combined.StableOrbit
import Research.Combined.OrbitMean
import Research.Combined.SeriesBound

/-! The analytic part of the ray projector. The input is the fixed series, not a
list of polynomials defining ray fields. Coefficients are obtained by taking the
distinct mean on the stable component of its ordinary congruence graph. -/
noncomputable section
namespace TorsionFields.Combined
open NumberField Hilbert12 Polynomial IntermediateField
open scoped Classical TorsionFields.Ray

def samples {K : Type} [Field K] [Algebra K ℂ] (x : K) (n : ℕ) :=
  F (algebraMap K ℂ x) (principal (n+1))

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {x : K} {z : ℂ}
    {m : Modulus K}

lemma samples_row (h : Good x) : Row (samples x) := by
  let X := algebraMap K ℂ x
  let k := fun n : ℕ => n + 2
  have hk : Idx k := Idx.id.add (.const 2)
  have hpos : ∀ n, 2 ≤ k n := fun n => Nat.le_add_left _ _
  have hc := Idx.card_blocks hk hpos
  have hsum := Row.sum_blocks hk hpos (fun _ b => b.C X 1)
    (fun _ hi _ hb => hb.C (hk.comp hi) h.2.1 (Scalar.alg x))
  have hne (n : ℕ) : (Fintype.card (Block (k n)) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_pos (hpos n)).ne'
  exact row_of_block_avgs X ((Row.one.add GridOuter.row_bit_one).mul
    ((hsum.div hc.row hne).pow hk))

lemma principal_tor (n : ℕ) : principal (n+1) ∈ torsion :=
  ⟨_,Nat.succ_pos n,(principal_primitive (n+1)).pow_eq_one⟩

lemma samples_mem (h : Good x) (n : ℕ) : samples x n ∈ KAb K :=
  (specialization x h.1 h.2.1).abelian _ (principal_tor n)

lemma beam_eq (hz : z ∈ KAb K) (a : PrimeTo m) :
    beam m z a.val = projected (ray m) z ((cft K).artin m a) :=
  (beam_eq_projected_and_fiber_finite m (abelian_algebraic (mem_KAb.mp hz)) a (hit_iff hz a)).1

private lemma beam_empty {I : Ideal (𝓞 K)} (h : I ∉ PrimeTo m) :
    fiber m z I = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun y hy => ?_
  obtain ⟨_,_,⟨_,a,_,rfl,_⟩,_⟩ := (show Hit m z I y from hy) 0
  exact h a.property

private lemma beam_finite (m : Modulus K) (hz : z ∈ KAb K) (I : Ideal (𝓞 K)) :
    (fiber m z I).Finite := by
  by_cases h : I ∈ PrimeTo m
  · let a : PrimeTo m := ⟨I,h⟩
    exact (beam_eq_projected_and_fiber_finite m (abelian_algebraic (mem_KAb.mp hz)) a
      (hit_iff hz a)).2
  · rw [beam_empty h]
    exact Set.finite_empty

private lemma beam_member (m : Modulus K) (hz : z ∈ KAb K) (I : Ideal (𝓞 K)) :
    beam m z I ∈ ray m := by
  by_cases h : I ∈ PrimeTo m
  · rw [beam_eq hz (⟨I,h⟩ : PrimeTo m)]
    exact Subtype.property _
  · simp [beam, beam_empty h, distinctMean]

lemma algebraic_of_abelian (hz : z ∈ KAb K) : IsAlgebraic ℚ z := by
  have : Algebra.IsAlgebraic ℚ (KAb K) := .trans ℚ K _
  exact (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (⟨z,hz⟩ : KAb K)).algHom
    (KAb K).val.toRingHom.toRatAlgHom

private lemma beam_algebraic (m : Modulus K) (hz : z ∈ KAb K) (I : Ideal (𝓞 K)) :
    IsAlgebraic ℚ (beam m z I) :=
  algebraic_of_abelian (abelian_le_KAb (ray m) (beam_member m hz I))

/-- The gate can recover each coefficient, even if the given ideal does not
represent a unit class (its fiber is then empty). -/
lemma Row.beam {M : ℕ → Modulus K} {u : ℕ → ℂ} {I : ℕ → Ideal (𝓞 K)}
    (hm : ModSeq M) (hu : Row u) (ha : ∀ n, u n ∈ KAb K) (hi : Listed (ideals K) I) :
    Row (fun n => Combined.beam (M n) (u n) (I n)) := by
  let y (n k : ℕ) := aeval (u n) ((polys K).read k)
  have hrow : Row (fun n => y n.unpair.1 n.unpair.2) :=
    (Listed.read (polys K) Idx.right).aeval (hu.comp .left)
  have halg (n k) : IsAlgebraic ℚ (y n k) :=
    isAlgebraic_aeval _ (algebraic_of_abelian (ha n))
  apply row_distinctMean (S := fun n => fiber (M n) (u n) (I n)) (y := y)
    (fun n => beam_finite _ (ha n) _) _ halg hrow
  · exact Test.hit Test.sameRay (hm.comp .left) (hu.comp .left)
      (fun _ => algebraic_of_abelian (ha _)) (hi.comp .left) hrow (fun _ => halg _ _)
  · intro n v hv
    obtain ⟨w,_,_,he⟩ := (show Hit (M n) (u n) (I n) v from hv) 0
    obtain ⟨j,hj⟩ := (polys K).onto w.2
    exact ⟨j,by simp only [y,hj,he]⟩

theorem Test.separates {M : ℕ → Modulus K} {u : ℕ → ℂ}
    (hm : ModSeq M) (hu : Row u) (ha : ∀ n, u n ∈ KAb K) :
    Test (fun n => Separates (M n) (u n)) := by
  unfold Separates
  apply Test.allBook (ideals K)
  have hI := Listed.read (ideals K) Idx.right
  have h₀ := Listed.const (ideals K) 1
  have h {J : ℕ → Ideal (𝓞 K)} (hj : Listed (ideals K) J) :=
    Row.beam (hm.comp .left) (hu.comp .left) (fun _ => ha _) hj
  refine (Test.primeTo (hm.comp .left) hI).imp (Test.imp ?_ (Test.sameRay (hm.comp .left) hI h₀))
  exact (h hI).eq (h h₀) (fun _ => beam_algebraic _ (ha _) _) (fun _ => beam_algebraic _ (ha _) _)

lemma Row.selected {M : ℕ → Modulus K} {u : ℕ → ℂ} {I : ℕ → Ideal (𝓞 K)}
    (hu : Row u) (ha : ∀ n, u n ∈ KAb K) (hm : ModSeq M) (hi : Listed (ideals K) I) :
    Row (fun n => Combined.selected u (M n) (I n)) := by
  have hj : Idx (fun n => firstLevel u (M n)) :=
    Idx.least (r := fun n j => Separates (M n) (u j))
      (Test.separates (hm.comp .left) (hu.comp .right) fun _ => ha _)
  exact Row.beam hm (hu.comp hj) (fun _ => ha _) hi

lemma selected_equal {I J : Ideal (𝓞 K)} (h : Good x) (he : SameRay m I J) :
    selected (samples x) m I = selected (samples x) m J := by
  obtain ⟨a,b,rfl,rfl,hab⟩ := he
  unfold selected
  rw [beam_eq (samples_mem h _) a,beam_eq (samples_mem h _) b]
  simp only [ClassFieldTheory.artin,MonoidHom.comp_apply,hab]

/-- A bounded row on ground records. The same row works at every modulus. -/
theorem ground_coefficients (h : Good x) :
    ∃ w : ℕ → ℂ, Row w ∧ (∃ B : ℝ, ∀ n, ‖w n‖ ≤ B) ∧
      ∀ n (m : Modulus K) I, Reads n m I → w n = selected (samples x) m I := by
  obtain ⟨w,hw,hv,hz⟩ := exists_record_row (selected (samples x)) Test.reads
    (fun hm hi => Row.selected (samples_row h) (samples_mem h) hm hi)
    (fun _ _ _ => selected_equal h)
  obtain ⟨B,hB⟩ := torsion_projected_bounded x h.2.1
  refine ⟨w,hw,⟨max B 0, fun n => ?_⟩,hv⟩
  by_cases hn : ∃ m : Modulus K, ∃ I, Reads n m I
  · obtain ⟨m,I,hr⟩ := hn
    obtain ⟨_,_,a,rfl,_⟩ := hr.2.2
    rw [hv n m _ hr,selected,beam_eq (samples_mem h _) a]
    exact (hB m (cft K) _ (principal_tor _) _).trans (le_max_left _ _)
  · rw [hz n hn, norm_zero]
    exact le_max_right _ _

end TorsionFields.Combined
