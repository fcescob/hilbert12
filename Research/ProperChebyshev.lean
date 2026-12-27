import Mathlib.Algebra.Polynomial.Homogenize
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Polynomial.Dickson
import Mathlib.Tactic.LinearCombination

namespace TorsionFields.Rigidity.ProperRealization.ChebyshevLine

open Polynomial

section Forms

variable (R : Type*) [CommRing R]

/-- Homogeneous coordinates of the projective Chebyshev map. The Dickson
normalization uses `t + t⁻¹` without dividing by two, also over primes above two. -/
noncomputable def forms (n : ℕ) : Fin 2 → MvPolynomial (Fin 2) R :=
  ![(dickson 1 (1 : R) n).homogenize n, MvPolynomial.X 1 ^ n]

theorem homogeneous (n : ℕ) (i : Fin 2) : (forms R n i).IsHomogeneous n := by
  fin_cases i
  · exact isHomogeneous_homogenize _
  · exact MvPolynomial.isHomogeneous_X_pow _ _

variable [Nontrivial R]

private theorem degree_bound (n : ℕ) : (dickson 1 (1 : R) n).natDegree ≤ n := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [dickson_zero]
    exact (natDegree_sub_le _ _).trans (by simp)
  | one => simp
  | more n h₀ h₁ =>
    rw [dickson_add_two, C_1, one_mul]
    apply (natDegree_sub_le _ _).trans
    refine max_le (natDegree_mul_le.trans ?_) (h₀.trans (by omega))
    rw [natDegree_X]
    omega

private theorem affine_chart (n : ℕ) :
    (MvPolynomial.aeval ![X, 1] : MvPolynomial (Fin 2) R →ₐ[R] R[X]).comp
      (MvPolynomial.aeval (forms R n)) = MvPolynomial.aeval ![dickson 1 (1 : R) n, 1] := by
  ext i
  fin_cases i <;> simp [forms, degree_bound R]

/-- Strict composition already as polynomial pairs, before projectivizing. -/
theorem compose (m n : ℕ) (i : Fin 2) :
    MvPolynomial.aeval (forms R m) (forms R n i) = forms R (m * n) i := by
  fin_cases i
  · symm
    apply homogenize_eq_of_isHomogeneous ((homogeneous R n 0).aeval _ (homogeneous R m))
    rw [← AlgHom.comp_apply, affine_chart]
    change MvPolynomial.aeval ![dickson 1 (1 : R) m, 1] ((dickson 1 (1 : R) n).homogenize n) = _
    rw [aeval_homogenize_of_eq_one (degree_bound R n) _ rfl, mul_comm m n,
      dickson_one_one_mul, comp_eq_aeval]
    rfl
  · change MvPolynomial.aeval (forms R m) (MvPolynomial.X 1 ^ n) = MvPolynomial.X 1 ^ (m * n)
    rw [map_pow, MvPolynomial.aeval_X, pow_mul]
    rfl

theorem commute (m n : ℕ) (i : Fin 2) :
    MvPolynomial.aeval (forms R m) (forms R n i) = MvPolynomial.aeval (forms R n) (forms R m i) := by
  rw [compose, compose, mul_comm]

private theorem recurrence (n : ℕ) :
    forms R (n + 2) 0 = forms R (n + 1) 0 * MvPolynomial.X 0 -
      forms R n 0 * MvPolynomial.X 1 ^ 2 := by
  apply homogenize_eq_of_isHomogeneous
    (((homogeneous R (n + 1) 0).mul (MvPolynomial.isHomogeneous_X R 0)).sub
      ((homogeneous R n 0).mul (MvPolynomial.isHomogeneous_X_pow 1 2)))
  simp [forms, degree_bound R, dickson_add_two, mul_comm]

/-- On the line at infinity the first coordinate is the monomial `Xⁿ`. -/
theorem infinity {n : ℕ} (hn : 0 < n) (z : Fin 2 → R) (hz : z 1 = 0) :
    MvPolynomial.eval z (forms R n 0) = z 0 ^ n := by
  induction n with
  | zero => exact (Nat.not_lt_zero _ hn).elim
  | succ n ih =>
    cases n with
    | zero => simp [forms]
    | succ n =>
      rw [recurrence, map_sub, map_mul, map_mul, map_pow, MvPolynomial.eval_X,
        MvPolynomial.eval_X, ih (Nat.succ_pos _), hz, zero_pow (by decide : (2 : ℕ) ≠ 0),
        mul_zero, sub_zero, pow_succ (z 0) (n + 1)]

omit [Nontrivial R] in
private theorem prime_power (p : ℕ) [Fact p.Prime] [CharP R p] (e : ℕ) :
    dickson 1 (1 : R) (p ^ e) = X ^ (p ^ e) := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, dickson_one_one_mul, ih, dickson_one_one_charP R p, X_pow_comp,
      ← pow_mul, mul_comm p]

omit [Nontrivial R] in
/-- Reduction is componentwise cardinality-power Frobenius as a polynomial
identity, not just on the finite set of rational points. -/
theorem reduction (v : Ideal R) [v.IsMaximal] [Finite (R ⧸ v)] (i : Fin 2) :
    MvPolynomial.map (Ideal.Quotient.mk v) (forms R (Nat.card (R ⧸ v)) i) =
      MvPolynomial.X i ^ Nat.card (R ⧸ v) := by
  let := Fintype.ofFinite (R ⧸ v)
  let := Ideal.Quotient.field v
  obtain ⟨p, hp, e, hprime, he⟩ := FiniteField.card' (R ⧸ v)
  have : Fact p.Prime := ⟨hprime⟩
  rw [Nat.card_eq_fintype_card, he]
  fin_cases i
  · simp [forms, ← homogenize_map, map_dickson, prime_power _ p]
  · simp [forms]

end Forms

section Points

variable {L : Type*} [Field L]

/-- The projective forms have no common zero over any field except the origin. -/
theorem no_basepoint {n : ℕ} (hn : 0 < n) (z : Fin 2 → L) (hz : z ≠ 0) :
    ∃ i, MvPolynomial.eval z (forms L n i) ≠ 0 := by
  by_cases h : z 1 = 0
  · refine ⟨0, ?_⟩
    rw [infinity L hn _ h]
    apply pow_ne_zero
    intro h₀
    apply hz
    funext i
    fin_cases i <;> assumption
  · exact ⟨1, by simpa [forms] using pow_ne_zero n h⟩

/-- Projective coordinates on field-valued points; `none` is infinity. -/
noncomputable def onLine (n : ℕ) : Option L → Option L :=
  Option.map fun x ↦ (dickson 1 (1 : L) n).eval x

theorem onLine_affine {n : ℕ} (z : Fin 2 → L) (hz : z 1 ≠ 0) :
    onLine n (some (z 0 / z 1)) = some (MvPolynomial.eval z (forms L n 0) /
      MvPolynomial.eval z (forms L n 1)) := by
  simp [forms, onLine, eval_homogenize (degree_bound L n) z hz, mul_div_cancel_right₀ _
    (pow_ne_zero n hz)]

private theorem onLine_trace {t : L} (ht : t ≠ 0) (n : ℕ) :
    onLine n (some (t + t⁻¹)) = some (t ^ n + (t ^ n)⁻¹) := by
  rw [onLine, Option.map_some, dickson_one_one_eval_add_inv _ _ (mul_inv_cancel₀ ht), inv_pow]

private theorem exists_trace [IsAlgClosed L] (x : L) :
    ∃ t : L, t ≠ 0 ∧ x = t + t⁻¹ := by
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_root (C (1 : L) * X ^ 2 + C (-x) * X + C 1)
    (by rw [degree_quadratic one_ne_zero]; norm_num)
  rw [IsRoot.def, eval_add, eval_add, eval_mul, eval_mul, eval_pow, eval_X, eval_C,
    eval_C, one_mul] at ht
  have h : t ≠ 0 := by rintro rfl; simp at ht
  refine ⟨t, h, ?_⟩
  apply mul_right_cancel₀ h
  rw [add_mul, inv_mul_cancel₀ h]
  linear_combination -ht

private theorem trace_collision {t : L} (ht : t ≠ 0) {i j : ℕ} (hij : i < j)
    (h : t ^ i + (t ^ i)⁻¹ = t ^ j + (t ^ j)⁻¹) : IsOfFinOrder t := by
  have h₁ := inv_mul_cancel₀ (pow_ne_zero i ht)
  have h₂ := inv_mul_cancel₀ (pow_ne_zero j ht)
  have eq : (t ^ i - t ^ j) * (t ^ i * t ^ j - 1) = 0 := by
    linear_combination (t ^ i * t ^ j) * h - t ^ j * h₁ + t ^ i * h₂
  rw [isOfFinOrder_iff_pow_eq_one]
  rcases mul_eq_zero.mp eq with h | h
  · refine ⟨j - i, Nat.sub_pos_of_lt hij, ?_⟩
    rw [pow_sub₀ t ht hij.le, ← sub_eq_zero.mp h, mul_inv_cancel₀ (pow_ne_zero _ ht)]
  · exact ⟨i + j, by omega, (pow_add t i j).trans (sub_eq_zero.mp h)⟩

/-- A point is contained in a finite simultaneous forward invariant set. -/
def FiniteOrbit {ι : Type*} (q : ι → ℕ) (x : Option L) : Prop :=
  ∃ T : Set (Option L), T.Finite ∧ x ∈ T ∧ ∀ y ∈ T, ∀ v, onLine (q v) y ∈ T

/-- A single degree greater than one detects torsion; a torsion trace has
finite orbit under the entire family, without any restriction on the other degrees. -/
theorem finiteOrbit_iff [IsAlgClosed L] {ι : Type*} {q : ι → ℕ} (hq : ∃ v, 1 < q v) (x : Option L) :
    FiniteOrbit q x ↔ x = none ∨ ∃ t : L, IsOfFinOrder t ∧ x = some (t + t⁻¹) := by
  constructor
  · rintro ⟨T, hT, hx, hs⟩
    cases x with
    | none => exact Or.inl rfl
    | some x =>
      obtain ⟨t, ht, rfl⟩ := exists_trace x
      obtain ⟨v, hv⟩ := hq
      refine Or.inr ⟨t, ?_, rfl⟩
      let f (n : ℕ) := some (t ^ (q v ^ n) + (t ^ (q v ^ n))⁻¹)
      have hf : Set.range f ⊆ T := by
        rw [Set.range_subset_iff]
        intro n
        induction n with
        | zero => simpa [f] using hx
        | succ n ih =>
          have h := hs _ ih v
          unfold f at h ⊢
          rwa [onLine_trace (pow_ne_zero _ ht), ← pow_mul, ← pow_succ] at h
      have hn : ¬ Function.Injective f := by
        intro hi
        have := (Set.finite_range_iff hi).mp (hT.subset hf)
        exact _root_.not_finite ℕ
      obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.mp hn
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · exact trace_collision ht (pow_right_strictMono₀ hv h) (Option.some.inj hab)
      · exact trace_collision ht (pow_right_strictMono₀ hv h) (Option.some.inj hab.symm)
  · rintro (rfl | ⟨t, ht, rfl⟩)
    · refine ⟨{none}, Set.finite_singleton _, rfl, ?_⟩
      rintro _ rfl _
      rfl
    · let f (k : Fin (orderOf t)) := some (t ^ k.val + (t ^ k.val)⁻¹)
      have hf (k : ℕ) : some (t ^ k + (t ^ k)⁻¹) ∈ Set.range f :=
        ⟨⟨k % orderOf t, Nat.mod_lt k ht.orderOf_pos⟩, by simp only [f, pow_mod_orderOf]⟩
      refine ⟨Set.range f, Set.finite_range _, by simpa using hf 1, ?_⟩
      rintro _ ⟨k, rfl⟩ v
      unfold f
      rw [onLine_trace (pow_ne_zero _ ht.isUnit.ne_zero), ← pow_mul]
      exact hf _

end Points

end TorsionFields.Rigidity.ProperRealization.ChebyshevLine
