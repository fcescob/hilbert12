import Research.Combined.Grid
import Universal.ConeBasic

noncomputable section
namespace TorsionFields.Combined
open Finset
open scoped Classical

private lemma logOneAddRow {z : ℕ → ℂ} (hz : Row z) (hu : ∀ n, ‖z n‖ < 1) :
    Row (fun n => Complex.log (1 + z n)) := by
  refine Row.sum (b := fun n j => (-1)^(j+1) * z n^j / (j : ℂ)) ?_
    (fun n => Complex.hasSum_taylorSeries_log (hu n))
  simp only [div_eq_mul_inv]
  exact ((Row.one.neg.pow (Idx.right.add (.const 1))).mul ((hz.comp .left).pow .right)).mul
    (Idx.right.row.inv₀ (fun _ => isAlgebraic_natCast _))

private lemma residueTest {m t s a : ℕ → ℕ} (hm : Idx m) (ht : Idx t) (hs : Idx s) (ha : Idx a) :
    Test (fun n => (t n : ZMod (m n)) * (s n : ZMod (m n)) = a n) := by
  refine ((Idx.map₂ Primrec.nat_mod (ht.mul hs) hm).eq
    (Idx.map₂ Primrec.nat_mod ha hm)).congr fun n => ?_
  rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_mul]

private lemma unitTest {m t : ℕ → ℕ} (hm : Idx m) (ht : Idx t) (hm0 : ∀ n, NeZero (m n)) :
    Test (fun n => IsUnit (t n : ZMod (m n))) := by
  refine (Test.ex (r := fun n j => (t n : ZMod (m n)) * (j : ZMod (m n)) = (↑(1 : ℕ)))
    (residueTest (hm.comp .left) (ht.comp .left) .right (.const 1))).congr fun n => ?_
  let _ := hm0 n
  simp only [Nat.cast_one, isUnit_iff_exists_inv]
  exact ⟨fun ⟨j,h⟩ => ⟨j,h⟩, fun ⟨u,h⟩ => ⟨u.val, by rwa [ZMod.natCast_zmod_val]⟩⟩

/-- Use a genuine unit even for the entries which the product gate will discard. -/
private def unitAt (m t : ℕ) : (ZMod m)ˣ :=
  if h : IsUnit (t : ZMod m) then h.unit else 1

private lemma unitAtIdx {m t : ℕ → ℕ} (hm : Idx m) (ht : Idx t)
    (hu : Test (fun n => IsUnit (t n : ZMod (m n)))) :
    Idx (fun n => (unitAt (m n) (t n)).val.val) := by
  refine (Idx.map₂ Primrec.nat_mod (Idx.ite hu ht (.const 1)) hm).congr fun n => ?_
  rw [← ZMod.val_natCast]
  by_cases h : IsUnit (t n : ZMod (m n))
  · rw [ite_eq_left h, unitAt, dite_eq_left h, IsUnit.unit_spec]
  · rw [ite_eq_right h, Nat.cast_one, unitAt, dite_eq_right h, Units.val_one]

/-- Solve `v j = a` in the varying residue ring, then take the canonical exponent. -/
private lemma exponentIdx {m a : ℕ → ℕ} (hm : Idx m) (ha : Idx a) (hm0 : ∀ n, NeZero (m n))
    {v : ∀ n, (ZMod (m n))ˣ} (hv : Idx (fun n => (v n).val.val)) :
    Idx (fun n => ((a n : ZMod (m n)) * (v n)⁻¹.val).val) := by
  let r (n j : ℕ) := (v n).val * (j : ZMod (m n)) = a n
  have hr : Test (fun n => r n.unpair.1 n.unpair.2) := by
    refine (residueTest (hm.comp .left) (hv.comp .left) .right (ha.comp .left)).congr fun n => ?_
    let _ := hm0 n.unpair.1
    rw [ZMod.natCast_zmod_val]
  refine (Idx.map₂ Primrec.nat_mod (Idx.least (r := r) hr) hm).congr fun n => ?_
  let _ := hm0 n
  have h : r n ((a n : ZMod (m n)) * (v n)⁻¹.val).val := by
    unfold r
    rw [ZMod.natCast_zmod_val, mul_left_comm, Units.mul_inv, mul_one]
  have hs : (v n).val * (least (r n) : ZMod (m n)) = a n := least_spec ⟨_,h⟩
  rw [← ZMod.val_natCast, ← hs, mul_right_comm, Units.mul_inv, one_mul]

private lemma sumFinRow {m : ℕ → ℕ} (hm : Idx m) {f : ℕ → ℕ → ℂ}
    (hf : Row (fun n => f n.unpair.1 n.unpair.2)) :
    Row (fun n => ∑ j : Fin (m n), f n j.val) :=
  (Row.sum_range (b := f) hm hf).congr fun n => (Fin.sum_univ_eq_sum_range (f n) _).symm

variable {k i a : ℕ → ℕ} {b : ∀ n, Block (k n)} {X : ℂ}

private lemma evalRow (hb : GridRow b) (hk : Idx k) (hi : Idx i) (hX : IsAlgebraic ℚ X)
    {T : ℕ → ℂ} (hT : Row T) : Row (fun n => (b (i n)).eval X (T n)) := by
  let f (n r s : ℕ) := entry (b (i n)) r s * X^r * T n^s
  have he : Row (fun n => ∑ r : Fin (k (i n)+1), ∑ s : Fin (b (i n)).m, f n r.val s.val) := by
    refine sumFinRow ((hk.comp hi).add (.const 1))
      (f := fun n r => ∑ s : Fin (b (i n)).m, f n r s.val) ?_
    refine sumFinRow ((hb.m.comp hi).comp .left) (f := fun n s => f n.unpair.1 n.unpair.2 s) ?_
    exact ((hb.coeff ((hi.comp .left).comp .left) (Idx.right.comp .left) .right).mul
      ((Row.alg hX).pow (Idx.right.comp .left))).mul (((hT.comp .left).comp .left).pow .right)
  have h8 : Row (fun _ => 8) := by simpa using Row.rat 8
  refine (he.div (h8.pow (hk.comp hi)) (fun _ => pow_ne_zero _ (by norm_num : (8 : ℂ) ≠ 0))).congr
    fun n => ?_
  unfold Block.eval
  refine congrArg (· / (8:ℂ)^k (i n)) (sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_)
  unfold f entry
  rw [dite_eq_left ⟨r.isLt, s.isLt⟩]

private lemma rootRow (hb : GridRow b) (hk : Idx k) (hi : Idx i)
    (hx : ‖X‖ < 1) (hX : IsAlgebraic ℚ X) {v : ∀ n, (ZMod (b (i n)).m)ˣ}
    (hv : Idx (fun n => (v n).val.val)) : Row (fun n => (b (i n)).root X 1 (v n)) := by
  have hm := hb.m.comp hi
  have hm0 (n : ℕ) : ((b (i n)).m : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne (b (i n)).m
  have h2 : Row (fun _ => 2) := by simpa using Row.rat 2
  have hp : Row (fun n => principal (b (i n)).m) :=
    (((h2.mul .pi).mul .I).div hm.row hm0).exp
  have hz : Row (fun n => 1 * (b (i n)).arg X (v n)) :=
    Row.one.mul (evalRow hb hk hi hX (hp.pow hv))
  refine ((logOneAddRow hz ?_).div hm.row hm0).exp
  intro n
  rw [one_mul]
  have hk2 : (2 : ℝ) ≤ k (i n) := by exact_mod_cast (b (i n)).lo.trans (b (i n)).hi
  exact (norm_arg _ hx _).trans_lt (div_lt_self zero_lt_one (by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hk2 3
    linarith))

private def factor {l : ℕ} (p : Block l) (X : ℂ) (a t : ℕ) : ℂ :=
  if IsUnit (t : ZMod p.m) then
    p.root X 1 (unitAt p.m t) ^ ((a : ZMod p.m) * (unitAt p.m t)⁻¹.val).val
  else 1

private lemma factorProd {l : ℕ} (p : Block l) (X : ℂ) (a : ℕ) :
    (∏ t ∈ range p.m, factor p X a t) = p.R X 1 a := by
  unfold factor
  rw [← prod_filter, Block.R, Hilbert12.Circular.R]
  symm
  refine prod_bij (fun v _ => v.val.val) ?_ ?_ ?_ ?_
  · intro v _
    exact mem_filter.mpr ⟨mem_range.mpr v.val.val_lt, by rw [ZMod.natCast_zmod_val]; exact v.isUnit⟩
  · intro v _ w _ h
    exact Units.ext (ZMod.val_injective _ h)
  · intro t ht
    obtain ⟨ht,h⟩ := mem_filter.mp ht
    exact ⟨h.unit, mem_univ _, by rw [IsUnit.unit_spec, ZMod.val_natCast_of_lt (mem_range.mp ht)]⟩
  · intro v _
    have h : IsUnit (v.val.val : ZMod p.m) := by rw [ZMod.natCast_zmod_val]; exact v.isUnit
    have hu : unitAt p.m v.val.val = v := by
      apply Units.ext
      rw [unitAt, dite_eq_left h, IsUnit.unit_spec, ZMod.natCast_zmod_val]
    rw [hu]

private lemma circularRow (hb : GridRow b) (hk : Idx k) (hi : Idx i) (ha : Idx a)
    (hx : ‖X‖ < 1) (hX : IsAlgebraic ℚ X) : Row (fun n => (b (i n)).R X 1 (a n)) := by
  refine (Row.prod_range (b := fun n t => factor (b (i n)) X (a n) t) (hb.m.comp hi) ?_).congr
    fun n => factorProd _ _ _
  have hm := (hb.m.comp hi).comp .left
  have hu := unitTest hm .right (fun _ => inferInstance)
  have hv := unitAtIdx hm .right hu
  exact hu.ite ((rootRow hb hk (hi.comp .left) hx hX hv).pow
    (exponentIdx hm (ha.comp .left) (fun _ => inferInstance) hv)) .one

/-- A single analytic expression for the varying circular blocks at the endpoint `w = 1`. -/
theorem GridRow.C (hb : GridRow b) (hk : Idx k) (hx : ‖X‖ < 1) (hX : IsAlgebraic ℚ X) :
    Row (fun n => (b n).C X 1) := by
  have hs := Row.sum_range (b := fun n a => (b n).R X 1 a) hb.m (circularRow hb hk .left .right hx hX)
  refine (hs.div hb.m.row (fun n => by exact_mod_cast NeZero.ne (b n).m)).congr fun n => ?_
  unfold Block.C
  refine congrArg (· / ((b n).m : ℂ)) ?_
  symm
  refine sum_bij (fun a _ => a.val) (fun a _ => mem_range.mpr a.val_lt)
    (fun _ _ _ _ h => ZMod.val_injective _ h) ?_ ?_
  · intro a ha
    exact ⟨a, mem_univ _, ZMod.val_natCast_of_lt (mem_range.mp ha)⟩
  · intro a _
    rw [ZMod.natCast_zmod_val]

end TorsionFields.Combined
