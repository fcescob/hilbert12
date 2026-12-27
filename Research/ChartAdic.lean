import Mathlib.RingTheory.AdicCompletion.Basic

namespace TorsionFields.Rigidity

namespace Chart

variable {R : Type*} [CommRing R]

/-- A map gaining one power of `a` on differences has a unique fixed point.
The iterates starting at zero give its successive approximations. -/
theorem existsUnique_fixedPoint (a : R) [IsAdicComplete (Ideal.span {a}) R]
    (T : R → R) (step : ∀ (n : ℕ) (x y : R), a ^ n ∣ x - y → a ^ (n + 1) ∣ T x - T y) :
    ∃! x, T x = x := by
  have sep : ∀ x y : R, (∀ n : ℕ, a ^ n ∣ x - y) → x = y := by
    intro x y h
    rw [IsHausdorff.eq_iff_smodEq (I := Ideal.span {a})]
    simpa only [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, SModEq.sub_mem,
      Ideal.mem_span_singleton] using h
  let u (n : ℕ) := T^[n] 0
  have succ (n : ℕ) : u (n + 1) = T (u n) := Function.iterate_succ_apply' _ _ _
  have cauchy : ∀ {m n : ℕ}, m ≤ n → a ^ m ∣ u m - u n := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rintro (_ | n) h
      · exact False.elim (Nat.not_succ_le_zero _ h)
      rw [succ, succ n]
      exact step _ _ _ (ih (Nat.le_of_succ_le_succ h))
  obtain ⟨x, hx⟩ := IsPrecomplete.prec' (I := Ideal.span {a}) u (by
    intro m n h
    simpa only [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, SModEq.sub_mem,
      Ideal.mem_span_singleton] using cauchy h)
  simp only [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, SModEq.sub_mem,
    Ideal.mem_span_singleton] at hx
  have fixed : T x = x := by
    apply sep
    rintro (_ | n)
    · simp
    have h := hx (n + 1)
    rw [succ] at h
    simpa only [sub_sub_sub_cancel_left] using dvd_sub h (step n _ _ (hx n))
  refine ⟨x, fixed, fun y hy => sep _ _ ?_⟩
  intro n
  induction n with
  | zero => simp
  | succ n ih => simpa only [hy, fixed] using step n y x ih

/-- Invert `1 - c σ` by the twisted geometric series. The partial sums are
`(fun x => r + c * σ x)^[n] 0`; no continuity assumption on `σ` is needed. -/
theorem existsUnique_sub_mul_map (p : ℕ) [IsAdicComplete (Ideal.span {(p : R)}) R]
    (σ : R →+* R) {c : R} (hc : (p : R) ∣ c) (r : R) :
    ∃! b : R, b - c * σ b = r := by
  have step : ∀ (n : ℕ) (x y : R), (p : R) ^ n ∣ x - y →
      (p : R) ^ (n + 1) ∣ (r + c * σ x) - (r + c * σ y) := by
    intro n x y h
    rw [add_sub_add_left_eq_sub, ← mul_sub, ← map_sub, pow_succ']
    exact mul_dvd_mul hc (by simpa only [map_pow, map_natCast] using map_dvd σ h)
  simpa only [sub_eq_iff_eq_add, eq_comm (a := r + _)] using
    existsUnique_fixedPoint (p : R) (fun x => r + c * σ x) step

end Chart

end TorsionFields.Rigidity
