module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Ring.Aut
public import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.Choose

/-! Galois descent of the inverse-residue product. The acting group need not be
abelian. No action on the chosen radicals is assumed beyond equivariance of
their m-th powers. `z` indexes all m-th roots of unity additively. -/

@[expose] public noncomputable section
namespace Hilbert12.Circular
open Finset

variable {m : ℕ} [NeZero m] {L : Type*} [Field L]

/-- The factor indexed by `a` in the primitive order `m` block. -/
def R (r : (ZMod m)ˣ → L) (a : ZMod m) : L :=
  ∏ v : (ZMod m)ˣ, r v ^ (a * v⁻¹.val).val

/-- Winding after reindexing by the cyclotomic multiplier. -/
def phase (c : (ZMod m)ˣ) (e : (ZMod m)ˣ → ZMod m) : ZMod m :=
  ∑ v, (c * v)⁻¹.val * e v

omit [NeZero m] in
private lemma cancel (u v : (ZMod m)ˣ) : (u * v)⁻¹.val * u.val = v⁻¹.val := by
  rw [← Units.val_mul, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]

/-- The crossed change in the radicals induces an ordinary character. -/
theorem phase_comp (c d : (ZMod m)ˣ) (e f : (ZMod m)ˣ → ZMod m) :
    phase (c * d) (fun v => c.val * f v + e (d * v)) = phase c e + phase d f := by
  simp only [phase, mul_add, sum_add_distrib]
  rw [add_comm]
  congr 1
  · refine Fintype.sum_equiv (Equiv.mulLeft d) _ _ fun v => ?_
    simp [mul_assoc]
  · exact sum_congr rfl fun v _ => by rw [mul_assoc c, ← mul_assoc _ c.val, cancel]

/-- Changing the roots contributes a coboundary which vanishes in the phase. -/
theorem phase_change (c : (ZMod m)ˣ) (e t : (ZMod m)ˣ → ZMod m) :
    phase c (fun v => e v + c.val * t v - t (c * v)) = phase c e := by
  simp only [phase, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib]
  rw [sub_eq_iff_eq_add]
  congr 1
  symm
  refine Fintype.sum_equiv (Equiv.mulLeft c) _ _ fun v => ?_
  rw [← mul_assoc, cancel]
  rfl

omit [NeZero m] in
private lemma character_sum {ι : Type*} (z : AddChar (ZMod m) L) (s : Finset ι)
    (f : ι → ZMod m) : z (∑ i ∈ s, f i) = ∏ i ∈ s, z (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [sum_insert ha, prod_insert ha, z.map_add_eq_mul, ih]

private lemma transform (z : AddChar (ZMod m) L) (r : (ZMod m)ˣ → L)
    (σ : L ≃+* L) (c : (ZMod m)ˣ) (e : (ZMod m)ˣ → ZMod m)
    (hr : ∀ v, σ (r v) = z (e v) * r (c * v)) (a : ZMod m) :
    σ (R r a) = z ((c.val * a) * phase c e) * R r (c.val * a) := by
  have hw (v : (ZMod m)ˣ) : c.val * a * (c * v)⁻¹.val = a * v⁻¹.val := by
    rw [mul_comm c.val, mul_assoc, mul_comm c.val, cancel]
  simp only [R, map_prod, map_pow, hr, mul_pow, prod_mul_distrib]
  congr 1
  · unfold phase
    rw [mul_sum, character_sum]
    exact prod_congr rfl fun v _ => by
      rw [← z.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_zmod_val, ← mul_assoc, hw]
  · refine Fintype.prod_equiv (Equiv.mulLeft c) _ _ fun v => ?_
    change r (c * v) ^ _ = r (c * v) ^ (c.val * a * (c * v)⁻¹.val).val
    rw [hw]

variable {G : Type*} [Group G]

/-- The character and the full Galois orbit formula, deduced from the action
on roots of unity and the equivariance of the base radicands. -/
theorem descent (σ : G →* (L ≃+* L)) (c : G →* (ZMod m)ˣ)
    (z : AddChar (ZMod m) L) (hz : Function.Injective z)
    (hroots : ∀ y : L, y ^ m = 1 → ∃ t, z t = y)
    (hcyc : ∀ g t, σ g (z t) = z ((c g).val * t))
    (r : (ZMod m)ˣ → L) (hn : ∀ v, r v ≠ 0)
    (heq : ∀ g v, σ g (r v ^ m) = r (c g * v) ^ m) :
    ∃ χ : G →* L, ∀ g,
      (∀ a, σ g (R r a) = χ g ^ ((c g).val * a).val * R r ((c g).val * a)) ∧
      σ g (∑ a, R r a) = ∑ a : ZMod m, χ g ^ a.val * R r a := by
  have hex (g : G) (v : (ZMod m)ˣ) : ∃ t, σ g (r v) = z t * r (c g * v) := by
    obtain ⟨t, ht⟩ := hroots (σ g (r v) / r (c g * v)) (by
      rw [div_pow, ← map_pow, heq, div_self (pow_ne_zero _ (hn _))])
    exact ⟨t, (div_eq_iff (hn _)).mp ht.symm⟩
  choose e he using hex
  have comp (g h : G) (v : (ZMod m)ˣ) :
      e (g * h) v = (c g).val * e h v + e g (c h * v) := by
    apply hz
    apply mul_right_cancel₀ (hn (c (g * h) * v))
    rw [← he, map_mul σ, RingAut.mul_apply, he, map_mul (σ g), hcyc, he, map_mul c, mul_assoc (c g),
      z.map_add_eq_mul, mul_assoc]
  let j := fun g => phase (c g) (e g)
  have hj (g h : G) : j (g * h) = j g + j h := by
    unfold j
    rw [map_mul, funext (comp g h), phase_comp]
  have hj1 : j 1 = 0 := by
    have h := hj 1 1
    rw [one_mul] at h
    exact add_left_cancel (h.symm.trans (add_zero (j 1)).symm)
  let χ : G →* L := {
    toFun := fun g => z (j g)
    map_one' := by rw [hj1, z.map_zero_eq_one]
    map_mul' := fun g h => by rw [hj, z.map_add_eq_mul] }
  refine ⟨χ, fun g => ?_⟩
  have hg (a : ZMod m) : σ g (R r a) = χ g ^ ((c g).val * a).val * R r ((c g).val * a) := by
    change σ g (R r a) = z (j g) ^ _ * _
    rw [← z.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_zmod_val]
    exact transform z r (σ g) (c g) (e g) (he g) a
  refine ⟨hg, ?_⟩
  rw [map_sum]
  exact Fintype.sum_equiv (c g).mulLeft _ _ fun a => hg a

#print axioms phase_change
#print axioms descent
end Hilbert12.Circular
