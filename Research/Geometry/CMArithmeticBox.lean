import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.LinearAlgebra.Basis.Defs

/-! Two finite box arguments for the CM centralizer and the resulting Archimedean estimate. -/
namespace TorsionFields.Geometry.CMModel

variable {I : Type*} [Fintype I] {D C B p n : ℕ}

/-- The extra coordinate overcomes the constant in the torsion modulus as soon as
`B ≥ C ^ D`. The target can, in particular, be a finite subtype. -/
theorem exists_box_collision {α : Type*} [Finite α] (hI : Fintype.card I = D + 1)
    (hC : 0 < C) (hB : C ^ D ≤ B) (hα : Nat.card α ≤ (C * B + 1) ^ D)
    (f : (I → ℤ) → α) :
    ∃ x y : I → ℤ, x ≠ y ∧ f x = f y ∧
      (∀ i, 0 ≤ x i ∧ x i ≤ (B : ℤ)) ∧ (∀ i, 0 ≤ y i ∧ y i ≤ (B : ℤ)) := by
  classical
  let _ := Fintype.ofFinite α
  let point (x : I → Fin (B + 1)) (i : I) : ℤ := (x i).val
  have hsize : Fintype.card α < Fintype.card (I → Fin (B + 1)) := by
    rw [← Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, hI, pow_succ']
    refine hα.trans_lt ?_
    calc
      _ ≤ (C * (B + 1)) ^ D := Nat.pow_le_pow_left (by rw [Nat.mul_succ]; omega) _
      _ = C ^ D * (B + 1) ^ D := mul_pow _ _ _
      _ < _ := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_of_le hB) (Nat.pow_pos (Nat.succ_pos B))
  obtain ⟨x, y, hxy, he⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun z => f (point z)) hsize
  have hb (z : I → Fin (B + 1)) (i : I) : 0 ≤ point z i ∧ point z i ≤ (B : ℤ) := by
    have := (z i).isLt
    unfold point
    omega
  refine ⟨point x, point y, fun h => hxy ?_, he, hb x, hb y⟩
  funext i
  apply Fin.ext
  exact Int.ofNat_injective (congrFun h i)

/-- Subtracting the colliding points gives a nonzero relation with no factor of two
in the bound on its coefficients. -/
theorem exists_box_relation {A : Type*} [AddGroup A] [Finite A] (hI : Fintype.card I = D + 1)
    (hC : 0 < C) (hB : C ^ D ≤ B) (hA : Nat.card A ≤ (C * B + 1) ^ D)
    (f : (I → ℤ) →+ A) :
    ∃ x : I → ℤ, x ≠ 0 ∧ f x = 0 ∧ ∀ i, (x i).natAbs ≤ B := by
  obtain ⟨x, y, hne, he, hx, hy⟩ := exists_box_collision hI hC hB hA f
  refine ⟨x - y, sub_ne_zero.mpr hne, by rw [map_sub, he, sub_self], fun i => ?_⟩
  have := hx i
  have := hy i
  rw [Pi.sub_apply]
  omega

/-- Taking the slope divisible by the characteristic makes every box modulus usable. -/
theorem box_modulus_coprime (h : p ∣ C) (B : ℕ) : (C * B + 1).Coprime p := by
  rw [Nat.add_comm]
  exact Nat.Coprime.of_dvd_right h ((Nat.coprime_add_mul_left_left 1 C B).mpr
    (Nat.coprime_one_left C))

theorem coprime_cast_ne_zero (k : Type*) [Field k] [CharP k p] (hp : p.Prime)
    (h : n.Coprime p) : (n : k) ≠ 0 := by
  rw [Ne, CharP.cast_eq_zero_iff k p]
  exact hp.coprime_iff_not_dvd.mp h.symm

/-- Number the `C` half-open intervals of length `n/C` without rounding their endpoints. -/
private def residueCell (hC : 0 < C) (hn : 0 < n) (x : ℤ) : Fin C :=
  ⟨((C : ℤ) * (x % n) / n).toNat, by
    have hn' : 0 < (n : ℤ) := by exact_mod_cast hn
    have hC' : 0 < (C : ℤ) := by exact_mod_cast hC
    rw [Int.toNat_lt (Int.ediv_nonneg (mul_nonneg hC'.le (Int.emod_nonneg x hn'.ne')) hn'.le)]
    exact Int.ediv_lt_of_lt_mul hn' (mul_lt_mul_of_pos_left (Int.emod_lt_of_pos x hn') hC')⟩

private theorem residueCell_bound (hC : 0 < C) (hn : 0 < n) {x y : ℤ}
    (h : residueCell hC hn x = residueCell hC hn y) :
    C * (x % n - y % n).natAbs ≤ n := by
  have hn' : 0 < (n : ℤ) := by exact_mod_cast hn
  have nonneg (z : ℤ) : 0 ≤ (C : ℤ) * (z % n) / n :=
    Int.ediv_nonneg (mul_nonneg (Int.natCast_nonneg _) (Int.emod_nonneg z hn'.ne')) hn'.le
  have he : (C : ℤ) * (x % n) / n = (C : ℤ) * (y % n) / n := by
    rw [← Int.toNat_of_nonneg (nonneg x), ← Int.toNat_of_nonneg (nonneg y)]
    exact congrArg (fun t : Fin C => (t.val : ℤ)) h
  have lower (z : ℤ) := Int.ediv_mul_le ((C : ℤ) * (z % n)) hn'.ne'
  have upper (z : ℤ) := Int.lt_ediv_add_one_mul_self ((C : ℤ) * (z % n)) hn'
  have hlt : |(C : ℤ) * (x % n) - C * (y % n)| < (n : ℤ) := by
    have lx := lower x
    have ly := lower y
    have ux := upper x
    have uy := upper y
    rw [he] at lx ux
    rw [add_mul, one_mul] at ux uy
    rw [abs_sub_lt_iff]
    omega
  rw [← mul_sub, abs_mul, abs_of_nonneg (Int.natCast_nonneg _), Int.abs_eq_natAbs] at hlt
  exact_mod_cast hlt.le

/-- Simultaneous approximation modulo any positive `n`. Only `C ^ card I + 1`
multiples are needed, since the residues are sorted into exactly `C` cells per coordinate. -/
theorem exists_small_multiple (hC : 0 < C) (hn : 0 < n) (b : I → ℤ) :
    ∃ (r : ℕ) (c e : I → ℤ), 0 < r ∧ r ≤ C ^ Fintype.card I ∧
      (∀ i, (r : ℤ) * b i = (n : ℤ) * c i + e i) ∧ ∀ i, C * (e i).natAbs ≤ n := by
  classical
  let R := C ^ Fintype.card I
  let cells (t : Fin (R + 1)) (i : I) := residueCell hC hn ((t.val : ℤ) * b i)
  obtain ⟨u, v, huv, he⟩ : ∃ u v : Fin (R + 1), u.val < v.val ∧ cells u = cells v := by
    obtain ⟨x, y, hxy, he⟩ := Fintype.exists_ne_map_eq_of_card_lt cells (by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      exact Nat.lt_succ_self R)
    rcases lt_or_gt_of_ne hxy with h | h
    · exact ⟨x, y, h, he⟩
    · exact ⟨y, x, h, he.symm⟩
  refine ⟨v.val - u.val, fun i => (v.val : ℤ) * b i / n - (u.val : ℤ) * b i / n,
    fun i => (v.val : ℤ) * b i % n - (u.val : ℤ) * b i % n,
    Nat.sub_pos_of_lt huv, (Nat.sub_le _ _).trans (Nat.le_of_lt_succ v.isLt), ?_,
    fun i => residueCell_bound hC hn (congrFun he.symm i)⟩
  intro i
  rw [Nat.cast_sub huv.le, sub_mul, mul_sub, sub_add_sub_comm, Int.mul_ediv_add_emod,
    Int.mul_ediv_add_emod]

/-- A coefficient larger than a fixed multiple of `B` produces a nonzero quotient
vector with both the multiplier and the remainder small relative to the modulus.
We choose the modulus from `B` alone, below every offending coefficient. -/
theorem exists_coefficient_modulus (I : Type*) [Fintype I] (hC : 0 < C) (hp : p.Prime) :
    ∃ M : ℕ, ∀ (b : I → ℤ) (B : ℕ), 0 < B →
      M * B < Finset.univ.sup (fun i => (b i).natAbs) →
      ∃ (n r : ℕ) (c e : I → ℤ), 0 < n ∧ 0 < r ∧ n.Coprime p ∧ c ≠ 0 ∧
        (∀ i, (r : ℤ) * b i = (n : ℤ) * c i + e i) ∧ C * r * B ≤ n ∧
        ∀ i, C * (e i).natAbs ≤ n := by
  let R := C ^ Fintype.card I
  let S := p * (C * R)
  refine ⟨S + 1, fun b B hB hmax => ?_⟩
  let n := S * B + 1
  have hn : 0 < n := Nat.succ_pos _
  obtain ⟨r, c, e, hr, hrR, he, heB⟩ := exists_small_multiple hC hn b
  refine ⟨n, r, c, e, hn, hr, box_modulus_coprime (dvd_mul_right p (C * R)) B, ?_, he, ?_, heB⟩
  · obtain ⟨i, _, hi⟩ := Finset.lt_sup_iff.mp hmax
    have hnb : n ≤ (S + 1) * B := by
      rw [Nat.succ_mul]
      exact Nat.add_le_add_left hB _
    intro hc
    have hei := he i
    rw [hc, Pi.zero_apply, mul_zero, zero_add] at hei
    apply (hnb.trans_lt hi).not_ge
    calc
      (b i).natAbs ≤ r * (b i).natAbs := Nat.le_mul_of_pos_left _ hr
      _ = (e i).natAbs := by rw [← hei, Int.natAbs_mul, Int.natAbs_natCast]
      _ ≤ C * (e i).natAbs := Nat.le_mul_of_pos_left _ hC
      _ ≤ n := heB i
  · have hsmall : C * r ≤ S := (Nat.mul_le_mul_left C hrR).trans (Nat.le_mul_of_pos_left _ hp.pos)
    exact (Nat.mul_le_mul_right B hsmall).trans (Nat.le_succ _)

/-- For any complex realization, an exponential upper bound on the integral
coordinates of every positive power bounds the norm with no constant loss. -/
theorem norm_le_of_pow_coeff_bound {R : Type*} [Ring R] (basis : Module.Basis I ℤ R)
    (σ : R →+* ℂ) (a : R) {K T : ℝ} (hT : 0 < T)
    (h : ∀ j : ℕ, 0 < j → ∀ i, ((basis.repr (a ^ j) i).natAbs : ℝ) ≤ K * T ^ j) :
    ‖σ a‖ ≤ T := by
  let L := ∑ i, K * ‖σ (basis i)‖
  by_contra! hlt
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (max 1 L) ((one_lt_div hT).mpr hlt)
  have hj0 : 0 < j := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, pow_zero] at hj
    exact (le_max_left _ _).not_gt hj
  have hsum : ‖σ a‖ ^ j ≤ L * T ^ j := by
    rw [← norm_pow, ← map_pow, ← basis.sum_repr (a ^ j), map_sum]
    refine (norm_sum_le _ _).trans ?_
    unfold L
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [map_zsmul, zsmul_eq_mul, norm_mul, Complex.norm_intCast, ← Int.cast_abs,
      ← Nat.cast_natAbs]
    exact (mul_le_mul_of_nonneg_right (h j hj0 i) (norm_nonneg _)).trans_eq (mul_right_comm _ _ _)
  rw [div_pow] at hj
  exact ((div_le_iff₀ (pow_pos hT j)).mpr hsum).not_gt ((le_max_right _ _).trans_lt hj)

/-- For the scalar `a / m` of a Frobenius, even powers avoid rounding `√Q` in
the integral coefficient estimate. -/
theorem norm_div_le_sqrt_of_even_pow_coeff_bound {R : Type*} [Ring R]
    (basis : Module.Basis I ℤ R) (σ : R →+* ℂ) (a : R) {m : ℤ} {Q M : ℕ}
    (hm : m ≠ 0) (hQ : 0 < Q)
    (h : ∀ j : ℕ, 0 < j → ∀ i,
      (basis.repr (a ^ (2 * j)) i).natAbs ≤ M * (m.natAbs ^ 2 * Q) ^ j) :
    ‖σ a / (m : ℂ)‖ ≤ Real.sqrt Q := by
  have hm' : 0 < (m.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hm
  have hQ' : 0 < (Q : ℝ) := by exact_mod_cast hQ
  have hsq : ‖σ (a ^ 2)‖ ≤ (m.natAbs : ℝ) ^ 2 * Q := by
    refine norm_le_of_pow_coeff_bound basis σ (a ^ 2) (K := M)
      (mul_pos (pow_pos hm' _) hQ') (fun j hj i => ?_)
    rw [← pow_mul]
    exact_mod_cast h j hj i
  rw [map_pow, norm_pow] at hsq
  apply Real.le_sqrt_of_sq_le
  rw [norm_div, Complex.norm_intCast, ← Int.cast_abs, ← Nat.cast_natAbs, div_pow,
    div_le_iff₀ (pow_pos hm' _), mul_comm]
  exact hsq

#print axioms exists_box_collision
#print axioms exists_box_relation
#print axioms box_modulus_coprime
#print axioms coprime_cast_ne_zero
#print axioms exists_small_multiple
#print axioms exists_coefficient_modulus
#print axioms norm_le_of_pow_coeff_bound
#print axioms norm_div_le_sqrt_of_even_pow_coeff_bound

end TorsionFields.Geometry.CMModel
