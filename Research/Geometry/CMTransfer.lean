import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.OrderOfElement

/-! Exact multiplicative transfer for a possibly unnormalized cocycle with trivial action. -/
namespace TorsionFields.Geometry.CMModel
open Finset

variable {H E : Type*} [Group H] [CommGroup E] {k : H → H → E} {b : H → E}

/-- Along a complete orbit of left multiplication by `x`, the extra factors
from translating by `z` telescope, including the two occurrences of `k 1 z`. -/
private theorem cocycle_prod_orbit
    (hk : ∀ x y z, k x y * k (x * y) z = k y z * k x (y * z)) (x z : H) :
    ∏ i ∈ range (orderOf x), k x (x ^ i * z) = ∏ i ∈ range (orderOf x), k x (x ^ i) := by
  have step (i : ℕ) : k x (x ^ i * z) = k x (x ^ i) * (k (x ^ (i + 1)) z / k (x ^ i) z) := by
    rw [pow_succ', ← mul_div_assoc, hk, mul_div_cancel_left]
  simp_rw [step]
  rw [prod_mul_distrib, prod_range_div (fun i => k (x ^ i) z), pow_orderOf_eq_one, pow_zero,
    div_self', mul_one]

private theorem prod_power_blocks (f : H → E) (x : H) (m : ℕ) :
    ∏ i ∈ range (m * orderOf x), f (x ^ i) = (∏ i ∈ range (orderOf x), f (x ^ i)) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, prod_range_add, ih, pow_succ]
    simp only [pow_add, Nat.mul_comm m (orderOf x), pow_mul, pow_orderOf_eq_one, one_pow, one_mul]

variable [Fintype H]

/-- The product obtained by iterating a lift of `x` for `|H|` steps equals the
product over the entire group, not just up to a root of unity. -/
theorem cocycle_power_prod_eq_prod
    (hk : ∀ x y z, k x y * k (x * y) z = k y z * k x (y * z)) (x : H) :
    ∏ i ∈ range (Fintype.card H), k x (x ^ i) = ∏ z, k x z := by
  classical
  let Q := Quotient (QuotientGroup.rightRel (Subgroup.zpowers x))
  have hcard : Fintype.card H = Fintype.card Q * orderOf x := by
    have h := Fintype.card_congr (Subgroup.groupEquivQuotientProdSubgroup (s := Subgroup.zpowers x))
    rw [Fintype.card_prod, Fintype.card_zpowers, ← QuotientGroup.card_quotient_rightRel] at h
    exact h
  let enum (t : Q × Fin (orderOf x)) := x ^ t.2.val * t.1.out
  have hbij : Function.Bijective enum := by
    refine (Fintype.bijective_iff_surjective_and_card enum).mpr ⟨?_, by
      rw [Fintype.card_prod, Fintype.card_fin, hcard]⟩
    intro z
    let q : Q := Quotient.mk _ z
    have hz : z * q.out⁻¹ ∈ Subgroup.zpowers x :=
      QuotientGroup.rightRel_apply.mp (Quotient.exact' q.out_eq')
    obtain ⟨i, hi⟩ := (finEquivZPowers (isOfFinOrder_of_finite x)).surjective ⟨_, hz⟩
    have he : x ^ i.val = z * q.out⁻¹ := congrArg Subtype.val hi
    refine ⟨(q, i), ?_⟩
    change x ^ i.val * q.out = z
    rw [he, inv_mul_cancel_right]
  have orbit (q : Q) : (∏ i, k x (enum (q, i))) = ∏ i ∈ range (orderOf x), k x (x ^ i) :=
    (Fin.prod_univ_eq_prod_range (fun i => k x (x ^ i * q.out)) _).trans
      (cocycle_prod_orbit hk x q.out)
  have h := Fintype.prod_bijective enum hbij (fun t => k x (enum t)) (k x) (fun _ => rfl)
  rw [Fintype.prod_prod_type] at h
  simp_rw [orbit] at h
  rw [prod_const, card_univ] at h
  rw [hcard, prod_power_blocks, h]

/-- Multiplication over the last cocycle variable trivializes the `|H|`-th
power of the cocycle by the prescribed power products. -/
theorem cocycle_transfer
    (hk : ∀ x y z, k x y * k (x * y) z = k y z * k x (y * z))
    (hb : ∀ x, b x = ∏ i ∈ range (Fintype.card H), k x (x ^ i)) (x y : H) :
    k x y ^ Fintype.card H * b (x * y) = b x * b y := by
  have hprod (z : H) := (hb z).trans (cocycle_power_prod_eq_prod hk z)
  have perm : (∏ z, k x (y * z)) = ∏ z, k x z := Equiv.prod_comp (Equiv.mulLeft y) (k x)
  have h := Fintype.prod_congr (fun z => k x y * k (x * y) z) (fun z => k x (y * z) * k y z)
    (fun z => (hk x y z).trans (mul_comm _ _))
  rw [prod_mul_distrib, prod_const, card_univ, prod_mul_distrib, perm] at h
  rw [hprod, hprod, hprod]
  exact h

/-- Recursion form for the comparison factors of successive powers of a lift. -/
theorem cocycle_transfer_of_recursion {u : H → ℕ → E}
    (hk : ∀ x y z, k x y * k (x * y) z = k y z * k x (y * z))
    (h0 : ∀ x, u x 0 = 1) (hs : ∀ x n, u x (n + 1) = k x (x ^ n) * u x n)
    (hb : ∀ x, u x (Fintype.card H) = b x) (x y : H) :
    k x y ^ Fintype.card H * b (x * y) = b x * b y := by
  have hu (z : H) (n : ℕ) : u z n = ∏ i ∈ range n, k z (z ^ i) := by
    induction n with
    | zero => simp [h0]
    | succ n ih => rw [hs, ih, prod_range_succ_comm]
  exact cocycle_transfer hk (fun z => (hb z).symm.trans (hu z _)) x y

#print axioms cocycle_power_prod_eq_prod
#print axioms cocycle_transfer
#print axioms cocycle_transfer_of_recursion

end TorsionFields.Geometry.CMModel
