module

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality
import Mathlib.Tactic.Ring

/-! A mixed cyclotomic Fourier coefficient on an arbitrary subgroup of the units.

The bound is uniform in the subgroup, the character and the chosen primitive root.
The frequency `h` need not be prime to the order `n`. Negative frequencies are
covered by changing the sign of the unit `u`.
-/

@[expose] public noncomputable section
namespace Hilbert12.TwistedTorsion
open Finset AddChar
open scoped ComplexConjugate Classical

variable {n : ℕ} [NeZero n] {G : Type*} [CommGroup G] [Fintype G]

/-- A multiplicative character on a subgroup, extended by zero off the subgroup
in the additive Fourier transform. `ι` will be an embedding. -/
def S (ι : G →* (ZMod n)ˣ) (χ : G →* ℂ) (t : ZMod n) : ℂ :=
  ∑ a, χ a * ZMod.stdAddChar ((ι a : ZMod n) * t)

private lemma unit_norm (χ : G →* ℂ) (a : G) : ‖χ a‖ = 1 :=
  AddChar.norm_apply ((AddChar.toMonoidHomEquiv (A := Additive G) (M := ℂ)).symm χ)
    (Additive.ofMul a)

private lemma additive_sum (t : ZMod n) :
    ∑ j : ZMod n, ZMod.stdAddChar (t * j) = if t = 0 then (n : ℂ) else 0 := by
  split_ifs with h
  · simp [h, ZMod.card]
  · exact sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar n h)

variable {ι : G →* (ZMod n)ˣ} (χ : G →* ℂ)

/-- Counting-measure Parseval with the subgroup cut out before the transform. -/
theorem energy (hi : Function.Injective ι) :
    ∑ t : ZMod n, ‖S ι χ t‖ ^ 2 = (n : ℝ) * Fintype.card G := by
  let f (a : G) (t : ZMod n) := χ a * ZMod.stdAddChar ((ι a : ZMod n) * t)
  have orth (a b : G) :
      ∑ t, f a t * conj (f b t) = if a = b then (n : ℂ) else 0 := by
    have he (t : ZMod n) : f a t * conj (f b t) =
        χ a * conj (χ b) * ZMod.stdAddChar (((ι a : ZMod n) - (ι b : ZMod n)) * t) := by
      dsimp [f]
      rw [map_mul (starRingEnd ℂ), sub_mul, sub_eq_add_neg, map_add_eq_mul, map_neg_eq_conj]
      ring
    simp_rw [he]
    rw [← mul_sum, additive_sum]
    by_cases hab : a = b
    · subst b
      simp [Complex.mul_conj', unit_norm]
    · have hne : (ι a : ZMod n) - (ι b : ZMod n) ≠ 0 :=
        sub_ne_zero.mpr fun h => hab (hi (Units.ext h))
      simp [hab, hne]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_pow, ← Complex.mul_conj',
    Complex.ofReal_mul, Complex.ofReal_natCast]
  calc
    _ = ∑ a : G, ∑ b : G, ∑ t : ZMod n, f a t * conj (f b t) := by
      change ∑ t : ZMod n, (∑ a, f a t) * conj (∑ b, f b t) = _
      simp only [map_sum (starRingEnd ℂ), sum_mul]
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_comm]
    _ = _ := by simp [orth, mul_comm]

private lemma orbit_norm (ι : G →* (ZMod n)ˣ) (t : ZMod n) (a : G) :
    ‖S ι χ (t * (ι a : ZMod n))‖ = ‖S ι χ t‖ := by
  have he : χ a * S ι χ (t * (ι a : ZMod n)) = S ι χ t := by
    rw [S, S, mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft a) _ _ fun b => ?_
    change χ a * (χ b * ZMod.stdAddChar _) =
      χ (a * b) * ZMod.stdAddChar ((ι (a * b) : ZMod n) * t)
    rw [map_mul χ, map_mul ι, Units.val_mul, ← mul_assoc]
    congr 2
    ring
  rw [← he, norm_mul, unit_norm, one_mul]

omit [CommGroup G] in
/-- Multiplication by `h` determines multiplication by `gcd(n,h)`. The Euclidean
quotient of the latter product lies in `range (gcd n h)`. -/
private lemma image_bound (p : G → ZMod n) (hp : Function.Injective p) (h : ℕ) :
    Fintype.card G ≤ (univ.image (fun a => (h : ZMod n) * p a)).card * Nat.gcd n h := by
  let I := univ.image (fun a => (h : ZMod n) * p a)
  let g := Nat.gcd n h
  have hg : 0 < g := Nat.gcd_pos_of_pos_left h (NeZero.pos n)
  have heq : (g : ZMod n) = (h : ZMod n)⁻¹ * h := by
    rw [mul_comm, ZMod.mul_inv_eq_gcd, ZMod.val_natCast]
    exact congrArg Nat.cast (Nat.gcd_rec n h)
  let q (a : G) := g * (p a).val / n
  have hq (a : G) : q a < g := by
    apply (Nat.div_lt_iff_lt_mul (NeZero.pos n)).mpr
    exact Nat.mul_lt_mul_of_pos_left (p a).val_lt hg
  have hinj : Function.Injective (fun a => ((h : ZMod n) * p a, q a)) := by
    intro a b hab
    have he : (h : ZMod n) * p a = (h : ZMod n) * p b := congrArg Prod.fst hab
    have he' : g * (p a).val / n = g * (p b).val / n := congrArg Prod.snd hab
    have hm : g * (p a).val % n = g * (p b).val % n := by
      apply (ZMod.natCast_eq_natCast_iff' _ _ n).mp
      rw [Nat.cast_mul, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
        heq, mul_assoc, mul_assoc, he]
    apply hp
    apply ZMod.val_injective n
    apply Nat.eq_of_mul_eq_mul_left hg
    calc
      _ = g * (p a).val % n + n * (g * (p a).val / n) := (Nat.mod_add_div _ _).symm
      _ = g * (p b).val := by rw [he', hm, Nat.mod_add_div]
  have hi : (univ : Finset G).card ≤ (I ×ˢ range g).card :=
    card_le_card_of_injOn (fun a => ((h : ZMod n) * p a, q a))
      (fun a ha => mem_product.mpr ⟨mem_image_of_mem _ ha, mem_range.mpr (hq a)⟩)
      hinj.injOn
  simpa only [card_product, card_range, card_univ] using hi

/-- Uniform estimate `|∑ χ(a) e(hua/n)|² ≤ n gcd(n,h)` for arbitrary composite `n`.
There is no loss depending on the conductor of the twisting character. -/
theorem mixed_gauss_sq (hi : Function.Injective ι) (u : (ZMod n)ˣ) (h : ℕ) :
    ‖S ι χ ((h : ZMod n) * u.val)‖ ^ 2 ≤ (n : ℝ) * Nat.gcd n h := by
  let t := (h : ZMod n) * u.val
  let p (a : G) := (u * ι a).val
  let I := univ.image fun a => (h : ZMod n) * p a
  have hp : Function.Injective p := fun _ _ he => hi (mul_left_cancel (Units.ext he))
  have hcard : (Fintype.card G : ℝ) ≤ I.card * (Nat.gcd n h : ℝ) := by
    exact_mod_cast image_bound p hp h
  have bound : (I.card : ℝ) * ‖S ι χ t‖ ^ 2 ≤ (n : ℝ) * Fintype.card G := by
    calc
      _ = ∑ b ∈ I, ‖S ι χ b‖ ^ 2 := by
        rw [← nsmul_eq_mul, ← sum_const]
        refine sum_congr rfl fun b hb => ?_
        obtain ⟨a, _, rfl⟩ := mem_image.mp hb
        simp only [p, Units.val_mul, ← mul_assoc, orbit_norm, t]
      _ ≤ ∑ b : ZMod n, ‖S ι χ b‖ ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
      _ = _ := energy χ hi
  have hg : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  apply le_of_mul_le_mul_left _ hg
  calc
    _ ≤ (I.card * (Nat.gcd n h : ℝ)) * ‖S ι χ t‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
    _ = (I.card * ‖S ι χ t‖ ^ 2) * Nat.gcd n h := by ring
    _ ≤ ((n : ℝ) * Fintype.card G) * Nat.gcd n h :=
      mul_le_mul_of_nonneg_right bound (Nat.cast_nonneg _)
    _ = _ := by ring

#print axioms energy
#print axioms mixed_gauss_sq
end Hilbert12.TwistedTorsion
