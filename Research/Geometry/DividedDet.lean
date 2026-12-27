import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Derivation.Basic

/-! Nonvanishing of the divided Frobenius determinant in a function field.
The expansion only needs simultaneous eigenvectors to span, not a basis theorem:
a nonempty selection of derivative rows of total weight zero is dependent. -/

namespace TorsionFields.Geometry.DividedDet

open Matrix

variable {ι K L : Type*} [Field K] [Field L] [Algebra K L]
  {D : ι → Derivation K L L}

/-- Simultaneous weight for a family of derivations. The zero vector is allowed. -/
def HasWeight (D : ι → Derivation K L L) (a : ι → K) (x : L) : Prop :=
  ∀ j, D j x = algebraMap K L (a j) * x

/-- Finite sum of simultaneous eigenvectors, with no independence requirement. -/
def WeightSum (D : ι → Derivation K L L) (x : L) : Prop :=
  ∃ (α : Type) (_ : Fintype α) (u : α → L) (a : α → ι → K),
    (∀ i, HasWeight D (a i) (u i)) ∧ ∑ i, u i = x

variable {x y : L} {a b : ι → K}

lemma HasWeight.mul (hx : HasWeight D a x) (hy : HasWeight D b y) :
    HasWeight D (a + b) (x * y) := by
  intro j
  rw [Derivation.leibniz, hx j, hy j, Pi.add_apply, map_add, smul_eq_mul, smul_eq_mul]
  ring

lemma HasWeight.prod {α : Type*} (s : Finset α) {v : α → L} {w : α → ι → K}
    (h : ∀ i, HasWeight D (w i) (v i)) : HasWeight D (∑ i ∈ s, w i) (∏ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [HasWeight]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (h i).mul ih

lemma HasWeight.const_mul (hx : HasWeight D a x) (c : K) :
    HasWeight D a (algebraMap K L c * x) := by
  intro j
  rw [Derivation.leibniz, hx j, Derivation.map_algebraMap, smul_zero, add_zero,
    smul_eq_mul, mul_left_comm]

lemma HasWeight.weightSum (hx : HasWeight D a x) : WeightSum D x :=
  ⟨Unit, inferInstance, fun _ => x, fun _ => a, fun _ => hx, by simp⟩

lemma WeightSum.constant (hx : ∀ j, D j x = 0) : WeightSum D x :=
  HasWeight.weightSum (a := 0) (by simp [HasWeight, hx])

lemma WeightSum.add (hx : WeightSum D x) (hy : WeightSum D y) : WeightSum D (x + y) := by
  obtain ⟨α, _, u, a, hu, rfl⟩ := hx
  obtain ⟨β, _, v, b, hv, rfl⟩ := hy
  refine ⟨α ⊕ β, inferInstance, Sum.elim u v, Sum.elim a b, ?_, ?_⟩
  · rintro (i | j)
    · exact hu i
    · exact hv j
  · rw [Fintype.sum_sum_type]; rfl

lemma WeightSum.mul (hx : WeightSum D x) (hy : WeightSum D y) : WeightSum D (x * y) := by
  obtain ⟨α, _, u, a, hu, rfl⟩ := hx
  obtain ⟨β, _, v, b, hv, rfl⟩ := hy
  refine ⟨α × β, inferInstance, fun i => u i.1 * v i.2, fun i => a i.1 + b i.2,
    fun i => (hu i.1).mul (hv i.2), ?_⟩
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]

lemma WeightSum.pow (hx : WeightSum D x) (n : ℕ) : WeightSum D (x ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact .constant fun j => (D j).map_one_eq_zero
  | succ n ih => rw [pow_succ]; exact ih.mul hx

/-- A constant which is a sum of nonzero weights vanishes. Eliminate one term at a
 time by applying `aᵢⱼ - Dⱼ`, which acts invertibly on the constant term. -/
lemma eq_zero_of_sum_weights {α : Type*} (s : Finset α) (w : α → ι → K) (v : α → L)
    (hx : HasWeight D 0 x) (hv : ∀ i, HasWeight D (w i) (v i))
    (hz : ∀ i ∈ s, w i = 0 → v i = 0) (hs : ∑ i ∈ s, v i = x) : x = 0 := by
  classical
  induction s using Finset.induction_on generalizing v x with
  | empty => simpa using hs.symm
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi] at hs
    by_cases h : w i = 0
    · rw [hz i (Finset.mem_insert_self i s) h, zero_add] at hs
      exact ih v hx hv (fun k hk => hz k (Finset.mem_insert_of_mem hk)) hs
    obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    have hc : algebraMap K L (w i j) ≠ 0 := (map_ne_zero _).mpr hj
    apply mul_left_cancel₀ hc
    rw [mul_zero]
    refine ih (fun k => algebraMap K L (w i j - w k j) * v k) (hx.const_mul _)
      (fun k => (hv k).const_mul _) ?_ ?_
    · intro k hk hk'
      rw [hz k (Finset.mem_insert_of_mem hk) hk', mul_zero]
    · have hD := congrArg (D j) hs
      rw [map_add, map_sum, hv i j, hx j, Pi.zero_apply, map_zero, zero_mul] at hD
      simp only [map_sub, sub_mul, ← hv _ j, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [← hs, mul_add]
      linear_combination -hD

section Determinant

variable [Fintype ι] [DecidableEq ι]

private lemma det_zero_of_row_sum (A : Matrix ι ι K) (c : ι → K)
    (hs : ∑ i, c i • A i = 0) (hn : ¬ ∀ i, c i = 0) : A.det = 0 := by
  by_contra h
  have hli : LinearIndependent K (fun i => A i) := linearIndependent_rows_of_det_ne_zero h
  rw [Fintype.linearIndependent_iff] at hli
  exact hn (hli c hs)

omit [Fintype ι] [DecidableEq ι] in
private lemma sum_weights_ne_zero {α : Type*} [Fintype α] (w : α → ι → K) (v : α → L)
    (hweight : ∀ r, HasWeight D (w r) (v r)) (z : α) (hwz : w z = 0) (hz : v z ≠ 0)
    (hzero : ∀ r, r ≠ z → w r = 0 → v r = 0) : ∑ r, v r ≠ 0 := by
  classical
  intro h
  have hneg : HasWeight D 0 (-v z) := by
    have hz' := hweight z
    rw [hwz] at hz'
    intro j
    rw [map_neg, hz' j, mul_neg]
  have h' := eq_zero_of_sum_weights (Finset.univ.erase z) w v hneg hweight
    (fun r hr => hzero r (Finset.mem_erase.mp hr).1)
    (by rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), h, zero_sub])
  exact hz (neg_eq_zero.mp h')

/-- A nonsingular constant diagonal stays nonsingular after adding the Jacobian
of arbitrary finite sums of weight vectors. This part is characteristic free. -/
theorem det_ne_zero_of_weightSum (D : ι → Derivation K L L) (d g : ι → L)
    (hd : ∀ i, d i ≠ 0) (hc : ∀ i j, D j (d i) = 0) (hg : ∀ i, WeightSum D (g i)) :
    (diagonal d + of fun i j => D j (g i)).det ≠ 0 := by
  classical
  unfold WeightSum at hg
  choose α inst u a hu hsum using hg
  let _ : ∀ i, Fintype (α i) := inst
  -- `none` picks the diagonal row, `some k` a summand of the derivative row.
  let row (i : ι) (o : Option (α i)) := o.elim ((1 : Matrix ι ι K) i) (a i)
  let val (i : ι) (o : Option (α i)) := o.elim (d i) (u i)
  let sel (i : ι) (o : Option (α i)) := o.elim (0 : K) (fun _ => 1)
  let R (i : ι) (o : Option (α i)) (j : ι) := val i o * algebraMap K L (row i o j)
  have he : diagonal d + of (fun i j => D j (g i)) = of (fun i => ∑ o, R i o) := by
    ext i j
    rw [Matrix.add_apply, of_apply, of_apply, Finset.sum_apply, Fintype.sum_option, ← hsum i, map_sum]
    congr 1
    · by_cases h : i = j <;> simp [R, val, row, one_apply, h]
    · apply Finset.sum_congr rfl
      intro k _
      rw [hu i k j, mul_comm]; rfl
  let T := ∀ i, Option (α i)
  let M (r : T) : Matrix ι ι K := of fun i => row i (r i)
  let w (r : T) : ι → K := ∑ i, sel i (r i) • M r i
  let v (r : T) := (of fun i => R i (r i)).det
  have hv (r : T) : v r = (∏ i, val i (r i)) * algebraMap K L (M r).det := by
    rw [RingHom.map_det, ← det_mul_column]; rfl
  have hweight (r : T) : HasWeight D (w r) (v r) := by
    rw [hv, mul_comm]
    apply HasWeight.const_mul
    apply HasWeight.prod
    intro i
    change HasWeight D (sel i (r i) • row i (r i)) (val i (r i))
    cases r i with
    | none => simp [sel, row, val, HasWeight, hc]
    | some k => simpa [sel, row, val] using hu i k
  let z : T := fun _ => none
  have hz : v z = ∏ i, d i := by
    have hM : M z = 1 := rfl
    rw [hv, hM, det_one, map_one, mul_one]; rfl
  have hwz : w z = 0 := by simp [w, z, sel]
  have hzero (r : T) (hr : r ≠ z) (hw : w r = 0) : v r = 0 := by
    have hm : (M r).det = 0 := by
      refine det_zero_of_row_sum _ (fun i => sel i (r i)) hw ?_
      intro hs
      apply hr
      funext i
      specialize hs i
      cases hi : r i with
      | none => rfl
      | some k => simp [hi, sel] at hs
    rw [hv, hm, map_zero, mul_zero]
  have hexp : (diagonal d + of fun i j => D j (g i)).det = ∑ r : T, v r := by
    rw [he]
    exact (detRowAlternating (R := L)).toMultilinearMap.map_sum R
  rw [hexp]
  apply sum_weights_ne_zero w v hweight z hwz _ hzero
  rw [hz]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => hd i

end Determinant

#print axioms det_ne_zero_of_weightSum

end TorsionFields.Geometry.DividedDet
