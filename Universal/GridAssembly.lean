import Universal.Grid

/-! Reduce modulo `T^m - 1`, invert the finite evaluation table, and assemble
its coded coordinates into a single block of the dyadic grid. -/

noncomputable section
namespace TorsionFields
open Filter Finset Polynomial
open scoped Classical Topology

variable {K : Type} [Field K] {m : ℕ}

section Reduction
variable [NeZero m]

def grouped (P : K[X]) (j : Fin m) : K :=
  ∑ i ∈ P.support with Fin.ofNat m i = j, P.coeff i

lemma eval_grouped (φ : K →+* ℂ) (P : K[X]) {t : ℂ} (ht : t^m = 1) :
    ∑ j : Fin m, φ (grouped P j) * t^j.val = P.eval₂ φ t := by
  rw [eval₂_eq_sum, Polynomial.sum,
    ← sum_fiberwise P.support (Fin.ofNat m) (fun i => φ (P.coeff i) * t^i)]
  refine sum_congr rfl fun j _ => ?_
  rw [grouped, map_sum, sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [← (mem_filter.mp hi).2, Fin.val_ofNat]
  have he : t^(i % m) = t^i := calc
    _ = t^(i % m + m * (i / m)) := by rw [pow_add, pow_mul, ht, one_pow, mul_one]
    _ = _ := by rw [Nat.mod_add_div]
  rw [he]

def inverseWeight (j r : Fin m) : ℂ :=
  ((principal m ^ r.val) ^ j.val)⁻¹ / (m : ℂ)

private lemma orthogonal_powers (i j : Fin m) :
    ∑ r : Fin m, (principal m ^ r.val) ^ i.val * inverseWeight j r =
      if i = j then 1 else 0 := by
  have h := principal_primitive m
  calc
    _ = (∑ r : Fin m, (principal m ^ i.val / principal m ^ j.val) ^ r.val) / (m : ℂ) := by
      rw [sum_div]
      refine sum_congr rfl fun r _ => ?_
      rw [inverseWeight, ← mul_div_assoc, ← div_eq_mul_inv, div_pow,
        pow_right_comm _ r.val i.val, pow_right_comm _ r.val j.val]
    _ = _ := by
      rw [Fin.sum_univ_eq_sum_range]
      split_ifs with hij
      · subst j
        simp [div_self, h.ne_zero (NeZero.ne m), NeZero.ne m]
      · have hne : principal m ^ i.val / principal m ^ j.val ≠ 1 :=
          div_ne_one_of_ne fun e => hij (Fin.ext (h.pow_inj i.isLt j.isLt e))
        rw [geom_sum_eq hne, div_pow, pow_right_comm _ i.val m, pow_right_comm _ j.val m,
          h.pow_eq_one, one_pow, one_pow, div_one, sub_self, zero_div, zero_div]

lemma extract_coord (b : Fin m → ℂ) (j : Fin m) :
    ∑ r : Fin m, (∑ i, b i * (principal m ^ r.val) ^ i.val) * inverseWeight j r = b j := by
  simp only [sum_mul, mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum, orthogonal_powers]
  simp

private lemma small_of_values {x : K} (y : Fin m → ℕ → K)
    (hv : ∀ (φ : K →+* ℂ) (t : ℂ), t^m = 1 → ∃ a : ℂ, (‖φ x‖ ≤ 1 → a = 0) ∧
      Rapid (fun k => ∑ i, φ (y i k) * t^i.val) a) (j : Fin m) : SmallCoord x (y j) := by
  intro φ
  let f (r : Fin m) (k : ℕ) := ∑ i, φ (y i k) * (principal m ^ r.val) ^ i.val
  have hs (r : Fin m) : ∃ a : ℂ, (‖φ x‖ ≤ 1 → a = 0) ∧ Rapid (f r) a :=
    hv φ _ (by rw [pow_right_comm, (principal_primitive m).pow_eq_one, one_pow])
  choose a ha hf using hs
  refine ⟨∑ r, a r * inverseWeight j r, fun hx => by simp [fun r => ha r hx], ?_⟩
  have inv : (fun k => ∑ r, f r k * inverseWeight j r) = fun k => φ (y j k) :=
    funext fun k => extract_coord (fun i => φ (y i k)) j
  rw [← inv]
  unfold Rapid at hf ⊢
  have hlim := tendsto_finsetSum (s := univ) (a := fun _ : Fin m => (0 : ℂ))
    (f := fun r (k : ℕ) => (k : ℂ)^4 * (f r k - a r) * inverseWeight j r) fun r _ => by
      simpa using (hf r).mul_const (inverseWeight j r)
  simpa only [sum_const_zero, ← sum_sub_distrib, ← sub_mul, mul_sum, ← mul_assoc] using hlim

end Reduction

private lemma grid_budget {k : ℕ} [NeZero m] (a : Fin (k+1) → Fin m → ℤ)
    (ha : ∀ i j, 100 * m * (k+1) * k^3 * (a i j).natAbs ≤ 8^k) :
    100 * k^3 * (∑ i, ∑ j, (a i j).natAbs) ≤ 8^k := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (show 0 < k+1 by omega) (NeZero.pos m))
  calc
    _ = ∑ i, ∑ j, 100 * m * (k+1) * k^3 * (a i j).natAbs := by
      simp only [← mul_sum]
      ring
    _ ≤ ∑ _i : Fin (k+1), ∑ _j : Fin m, 8^k :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => ha i j
    _ = _ := by simp [Nat.mul_assoc]

lemma eval_coded {k : ℕ} (Q : ℤ[X]) (hQ : Q.natDegree ≤ k) (φ : K →+* ℂ) (x : K) :
    ∑ i : Fin (k+1), (Q.coeff i.val : ℂ) * (φ x)^i.val = φ (Q.eval₂ (Int.castRingHom K) x) := by
  rw [eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hQ), ← Fin.sum_univ_eq_sum_range, map_sum]
  simp

variable [NumberField K]

/-- The individual coordinate codes fit the same grid at every sufficiently large level. -/
theorem represented_of_adjusted [Algebra K ℂ] {x : K} {m : ℕ} (hm : 2 ≤ m)
    {U : K[X]} {D : ℕ} (hD : 0 < D) (ha : Adjusted x m U D)
    (hc : ∀ y : ℕ → K, IntegralCoord D y → SmallCoord x y → Coded x m y) :
    Represented x m U := by
  let _ : NeZero m := ⟨by omega⟩
  obtain ⟨V, P, hint, hrel, hrap⟩ := ha
  let y (j : Fin m) (k : ℕ) := grouped (P k) j / ((8:K)^k / D) - if j = 0 then 1 else 0
  have scale (k : ℕ) (j : Fin m) :
      (8:K)^k * y j k = (D:K) * grouped (P k) j - if j = 0 then (8:K)^k else 0 := by
    have hd : (D:K) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
    dsimp [y]
    rw [mul_sub, mul_ite, mul_one, mul_zero]
    congr 1
    field_simp
  have integral (j : Fin m) : IntegralCoord D (y j) := by
    intro k
    refine ⟨grouped (P k) j, IsIntegral.sum _ (fun i _ => hint k i),
      if j = 0 then -(8:ℤ)^k else 0, ?_⟩
    rw [scale]
    split <;> simp [sub_eq_add_neg]
  have values (φ : K →+* ℂ) (t : ℂ) (ht : t^m = 1) (k : ℕ) :
      ∑ j, φ (y j k) * t^j.val = U.eval₂ φ t * ((V k).eval₂ φ t)^m - 1 := by
    have h := congrArg (Polynomial.eval₂ φ t) (hrel k)
    simp only [eval₂_mul, eval₂_C, eval₂_pow, map_pow φ, map_ofNat φ, map_natCast φ] at h
    have hs (j : Fin m) : (8:ℂ)^k * φ (y j k) =
        (D:ℂ) * φ (grouped (P k) j) - if j = 0 then (8:ℂ)^k else 0 := by
      simpa only [map_mul, map_pow, map_ofNat, map_sub, map_natCast, apply_ite φ,
        map_zero] using congrArg φ (scale k j)
    apply mul_left_cancel₀ (pow_ne_zero k (by norm_num : (8:ℂ) ≠ 0))
    rw [mul_sum, mul_sub, h, mul_one]
    simp_rw [← mul_assoc, hs, sub_mul, sum_sub_distrib, ite_mul, zero_mul,
      sum_ite_eq', ite_eq_left (mem_univ _), Fin.val_zero, pow_zero, mul_one]
    simp_rw [mul_assoc, ← mul_sum, eval_grouped φ _ ht]
  have small : ∀ j, SmallCoord x (y j) := by
    apply small_of_values
    intro φ t ht
    simp_rw [values φ t ht]
    exact hrap φ t ht
  have codes (j : Fin m) := hc (y j) (integral j) (small j)
  unfold Coded at codes
  filter_upwards [eventually_ge_atTop m, Filter.eventually_all.mpr codes] with k hk h
  choose Q hdeg heval hcoeff using h
  let num (i : Fin (k+1)) (j : Fin m) := (Q j).coeff i.val
  have hb := grid_budget num (fun i j => hcoeff j i.val)
  refine ⟨⟨m, hm, hk, num, hb⟩, rfl, V k, ?_⟩
  intro t ht
  rw [← eq_sub_iff_add_eq', ← values _ t ht k, Block.eval, sum_comm, sum_div]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_mul, eval_coded (Q j) (hdeg j), heval, map_mul, map_pow, map_ofNat,
    mul_assoc, mul_div_cancel_left₀ _ (pow_ne_zero k (by norm_num : (8:ℂ) ≠ 0))]

end TorsionFields
