import Research.Combined.Grid
import Universal.ValueOrbit

noncomputable section
namespace TorsionFields.Combined
open Finset

namespace GridOuter

lemma row_bit_one : Row (fun _ => bit 1) := by
  rw [bit_one]
  exact Row.I

lemma row_d : Row (fun k => (d k : ℂ)) := by
  have hfac : Idx Nat.factorial :=
    ⟨.index (.factorial (.variable 0)), fun n => .index (.factorial (.variable 0)) ![n]⟩
  have h := hfac.comp ((Idx.const 2).mul (Idx.id.pow (.const 2)))
  simpa only [d, Hilbert12.TorsionSeparation.factorialCoeff, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_natCast] using
    Row.one.div h.row (fun n => by exact_mod_cast Nat.factorial_ne_zero (2 * n ^ 2))

private lemma row_two : Row (fun _ => 2) := by simpa using (Idx.const 2).row

lemma row_principal : Row (fun n => principal (n + 1)) :=
  (((row_two.mul Row.pi).mul Row.I).div (Idx.id.add (.const 1)).row
    (fun n => by exact_mod_cast Nat.succ_ne_zero n)).exp

lemma row_W {i k : ℕ → ℕ} (hi : Idx i) (hk : Idx k) :
    Row (fun n => W (principal (i n + 1)) (k n + 1)) := by
  let f (n j : ℕ) := (1 - principal (i n + 1) ^ j) * (1 - (principal (i n + 1) ^ j)⁻¹)
  have hp := (row_principal.comp (hi.comp .left)).pow (Idx.right.add (.const 1))
  have hinv := hp.inv (fun _ => pow_ne_zero _ (Complex.exp_ne_zero _))
  refine (Row.prod_range (b := fun n j => f n (j + 1)) hk
    ((Row.one.sub hp).mul (Row.one.sub hinv))).congr fun n => ?_
  rw [← Nat.Ico_zero_eq_range]
  exact prod_Ico_add' (f n) 0 (k n) 1

private lemma sum_levels (n : ℕ) (f : ℕ → ℂ) :
    (∑ j ∈ range n, f (j + 2)) = ∑ k : Levels (n + 1), f k.val := by
  rw [sum_coe_sort, ← Ico_succ_right_eq_Icc, ← Nat.Ico_zero_eq_range]
  exact sum_Ico_add' f 0 n 2

end GridOuter

open GridOuter in
/-- At the root of order `n + 1`, the surviving levels are exactly `j + 2` for `j < n`. -/
theorem row_of_block_avgs (X : ℂ) (hB : Row (fun n => B (n + 2) X 1)) :
    Row (fun n => F X (principal (n + 1))) := by
  let f (n k : ℕ) := (d k : ℂ) * W (principal (n + 1)) k * B k X 1
  have hd := row_d.comp (Idx.right.add (.const 2))
  have hw := row_W Idx.left (Idx.right.add (.const 1))
  have hs := Row.sum_range (b := fun n j => f n (j + 2)) Idx.id
    ((hd.mul hw).mul (hB.comp .right))
  refine ((row_two.add row_principal).add hs).congr fun n => ?_
  rw [F_truncate X (Nat.succ_pos n) (principal_primitive (n + 1)).pow_eq_one]
  exact congrArg (2 + principal (n + 1) + ·) (sum_levels n (f n))

end TorsionFields.Combined
