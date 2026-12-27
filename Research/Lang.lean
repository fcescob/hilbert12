import Research.LangResidue
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-! Linear Lang descent in a complete local ring with maximal ideal `(p)`.
The correction map is additive, so an arbitrary prescribed residual solution
can be lifted by successive digits, without dividing by the characteristic. -/
namespace TorsionFields.Rigidity

open IsLocalRing Matrix Function

variable {R ι : Type*} [CommRing R] [IsLocalRing R] {p : ℕ}

private lemma smod_iff_dvd (hp : maximalIdeal R = Ideal.span {(p : R)})
    (n : ℕ) {x y : R} :
    x ≡ y [SMOD (maximalIdeal R ^ n • ⊤ : Submodule R R)] ↔ (p : R) ^ n ∣ x - y := by
  rw [SModEq.sub_mem]
  change x - y ∈ (maximalIdeal R ^ n) • (⊤ : Ideal R) ↔ _
  rw [Ideal.smul_eq_mul, Ideal.mul_top, hp, Ideal.span_singleton_pow, Ideal.mem_span_singleton]

private lemma matrix_congr_iff (hp : maximalIdeal R = Ideal.span {(p : R)})
    (n : ℕ) {X Y : Matrix ι ι R} :
    (∃ Z, X - Y = p ^ n • Z) ↔
      ∀ i j, X i j ≡ Y i j [SMOD (maximalIdeal R ^ n • ⊤ : Submodule R R)] := by
  simp only [smod_iff_dvd hp]
  constructor
  · rintro ⟨Z, hZ⟩ i j
    refine ⟨Z i j, ?_⟩
    simpa only [Matrix.sub_apply, Matrix.smul_apply, nsmul_eq_mul, Nat.cast_pow] using
      congrArg (fun M => M i j) hZ
  · intro h
    choose z hz using fun i j => dvd_def.mp (h i j)
    refine ⟨Matrix.of z, Matrix.ext fun i j => ?_⟩
    rw [Matrix.sub_apply, Matrix.smul_apply, nsmul_eq_mul, Nat.cast_pow, Matrix.of_apply, hz]

private lemma matrix_limit [IsAdicComplete (maximalIdeal R) R]
    (hp : maximalIdeal R = Ideal.span {(p : R)}) (X : ℕ → Matrix ι ι R)
    (hs : ∀ n, ∃ Z, X (n + 1) - X n = p ^ n • Z) :
    ∃ Y, ∀ n, ∃ Z, Y - X n = p ^ n • Z := by
  have conv (i j : ι) : ∃ y, ∀ n,
      X n i j ≡ y [SMOD (maximalIdeal R ^ n • ⊤ : Submodule R R)] := by
    apply IsPrecomplete.prec' (I := maximalIdeal R) (fun n => X n i j)
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => rfl
    | succ n h ih =>
      exact ih.trans (SModEq.mono (Submodule.pow_smul_top_le _ _ h)
        (((matrix_congr_iff hp n).mp (hs n) i j).symm))
  choose y hy using conv
  exact ⟨Matrix.of y, fun n => (matrix_congr_iff hp n).mpr fun i j => (hy i j n).symm⟩

/-- Lift surjectivity of an additive operator modulo `p`. Additivity alone
ensures that the operator respects every congruence in this filtration. -/
private lemma surjective_of_mod_p [IsAdicComplete (maximalIdeal R) R]
    (hp : maximalIdeal R = Ideal.span {(p : R)}) (D : Matrix ι ι R →+ Matrix ι ι R)
    (h : ∀ E, ∃ X Z, E - D X = p • Z) : Surjective D := by
  choose digit carry hstep using h
  intro E
  let e (n : ℕ) := carry^[n] E
  let X (n : ℕ) := ∑ i ∈ Finset.range n, p ^ i • digit (e i)
  have next (n : ℕ) : X (n + 1) = X n + p ^ n • digit (e n) := Finset.sum_range_succ _ _
  have err (n : ℕ) : E - D (X n) = p ^ n • e n := by
    induction n with
    | zero => simp [X, e]
    | succ n ih =>
      rw [next, map_add, map_nsmul, sub_add_eq_sub_sub, ih, ← smul_sub, hstep,
        pow_succ, mul_smul]
      simp only [e, iterate_succ_apply']
  obtain ⟨Y, hY⟩ := matrix_limit hp X fun n =>
    ⟨digit (e n), by rw [next, add_sub_cancel_left]⟩
  refine ⟨Y, Eq.symm (Matrix.ext fun i j => ?_)⟩
  rw [IsHausdorff.eq_iff_smodEq (I := maximalIdeal R)]
  intro n
  obtain ⟨Z, hZ⟩ := hY n
  apply (matrix_congr_iff hp n).mp _ i j
  refine ⟨e n - D Z, ?_⟩
  rw [smul_sub, ← err, ← map_nsmul, ← hZ, map_sub, sub_sub_sub_cancel_right]

variable [Fintype ι] [DecidableEq ι]

private lemma lift_matrix (R : Type*) [CommRing R] [IsLocalRing R]
    (A : Matrix ι ι (ResidueField R)) : ∃ X : Matrix ι ι R, (residue R).mapMatrix X = A := by
  choose x hx using fun i j => residue_surjective (R := R) (A i j)
  exact ⟨Matrix.of x, Matrix.ext hx⟩

private lemma matrix_residue_zero (hp : maximalIdeal R = Ideal.span {(p : R)})
    {X : Matrix ι ι R} (h : (residue R).mapMatrix X = 0) : ∃ Z, X = p • Z := by
  have hd (i j : ι) : (p : R) ∣ X i j := by
    rw [← Ideal.mem_span_singleton, ← hp, ← residue_eq_zero_iff]
    exact congrArg (fun M => M i j) h
  choose z hz using fun i j => dvd_def.mp (hd i j)
  exact ⟨Matrix.of z, Matrix.ext fun i j => by
    rw [Matrix.smul_apply, nsmul_eq_mul, Matrix.of_apply, hz]⟩

private def langDifference (σ : R ≃+* R) (A : Matrix ι ι R) : Matrix ι ι R →+ Matrix ι ι R where
  toFun X := X.map σ * A - X
  map_zero' := by rw [Matrix.map_zero σ (map_zero σ), zero_mul, sub_zero]
  map_add' X Y := by rw [Matrix.map_add σ (map_add σ), add_mul, add_sub_add_comm]

section Lifting
variable [Fact p.Prime] [CharP (ResidueField R) p]

private lemma reduce_langDifference (σ : R ≃+* R)
    (hσ : ∀ a, residue R (σ a) = residue R a ^ p) (A X : Matrix ι ι R) :
    (residue R).mapMatrix (langDifference σ A X) =
      ((residue R).mapMatrix X).map (frobenius (ResidueField R) p) *
        (residue R).mapMatrix A - (residue R).mapMatrix X := by
  change (residue R).mapMatrix (X.map σ * A - X) = _
  rw [map_sub, map_mul]
  have he : (residue R).mapMatrix (X.map σ) =
      ((residue R).mapMatrix X).map (frobenius (ResidueField R) p) :=
    Matrix.ext fun i j => hσ (X i j)
  rw [he]

/-- Lift a specified invertible residual solution, keeping its reduction.
The ring need not be a domain, and `p` need not be regular. -/
theorem lift_lang_matrix [IsAdicComplete (maximalIdeal R) R] [IsAlgClosed (ResidueField R)]
    (hp : maximalIdeal R = Ideal.span {(p : R)}) (σ : R ≃+* R)
    (hσ : ∀ a, residue R (σ a) = residue R a ^ p) (A : Matrix ι ι R)
    (B : Matrix ι ι (ResidueField R)) (hB : IsUnit B)
    (he : B.map (frobenius (ResidueField R) p) * (residue R).mapMatrix A = B) :
    ∃ X : Matrix ι ι R, IsUnit X ∧ (residue R).mapMatrix X = B ∧ X.map σ * A = X := by
  let D := langDifference σ A
  have hd : Surjective D := by
    apply surjective_of_mod_p hp
    intro E
    obtain ⟨x, hx⟩ := surjective_lang_correction hB he ((residue R).mapMatrix E)
    obtain ⟨X, hX⟩ := lift_matrix R x
    refine ⟨X, matrix_residue_zero hp ?_⟩
    rw [map_sub, reduce_langDifference σ hσ, hX, sub_eq_zero]
    exact hx.symm
  obtain ⟨X, hX⟩ := lift_matrix R B
  obtain ⟨E, hE⟩ : ∃ E, D X = p • E := by
    apply matrix_residue_zero hp
    rw [reduce_langDifference σ hσ, hX, he, sub_self]
  obtain ⟨Y, hY⟩ := hd E
  let Z := X - p • Y
  have hz : (residue R).mapMatrix Z = B := by
    dsimp only [Z]
    rw [map_sub, map_nsmul, ← Nat.cast_smul_eq_nsmul (ResidueField R),
      CharP.cast_eq_zero, zero_smul, sub_zero, hX]
  refine ⟨Z, ?_, hz, sub_eq_zero.mp (show D Z = 0 from ?_)⟩
  · rw [Matrix.isUnit_iff_isUnit_det, ← residue_ne_zero_iff_isUnit, RingHom.map_det, hz]
    exact ((Matrix.isUnit_iff_isUnit_det B).mp hB).ne_zero
  · dsimp only [Z]
    rw [map_sub, map_nsmul, hE, hY, sub_self]

end Lifting

/-- Linear Lang descent: in a complete local ring with maximal ideal `(p)` and
residue field `F̅_p`, every invertible Frobenius twist has a fixed row basis. -/
theorem exists_lang_matrix [Fact p.Prime] [IsAdicComplete (maximalIdeal R) R]
    [Algebra (ZMod p) (ResidueField R)] [IsAlgClosure (ZMod p) (ResidueField R)]
    (hp : maximalIdeal R = Ideal.span {(p : R)}) (σ : R ≃+* R)
    (hσ : ∀ a, residue R (σ a) = residue R a ^ p) (A : Matrix ι ι R) (hA : IsUnit A) :
    ∃ B : Matrix ι ι R, IsUnit B ∧ B.map σ * A = B := by
  have := IsAlgClosure.isAlgClosed (ZMod p) (K := ResidueField R)
  have : CharP (ResidueField R) p := (Algebra.charP_iff (ZMod p) _ p).mp inferInstance
  obtain ⟨b, hb, he⟩ := exists_residue_lang_matrix (p := p) _ (hA.map (residue R).mapMatrix)
  obtain ⟨B, hB, _, h⟩ := lift_lang_matrix hp σ hσ A b hb he
  exact ⟨B, hB, h⟩

/-- Group-valued form `σ(B) A = B`. -/
theorem exists_lang [Fact p.Prime] [IsAdicComplete (maximalIdeal R) R]
    [Algebra (ZMod p) (ResidueField R)] [IsAlgClosure (ZMod p) (ResidueField R)]
    (hp : maximalIdeal R = Ideal.span {(p : R)}) (σ : R ≃+* R)
    (hσ : ∀ a, residue R (σ a) = residue R a ^ p) (A : GeneralLinearGroup ι R) :
    ∃ B : GeneralLinearGroup ι R, GeneralLinearGroup.map σ.toRingHom B * A = B := by
  obtain ⟨B, hB, he⟩ := exists_lang_matrix hp σ hσ A.val A.isUnit
  exact ⟨hB.unit, Units.ext he⟩

section Fixed
variable [hprime : Fact p.Prime]

open Polynomial in
private lemma prime_field_digit {k : Type*} [Field k] [CharP k p]
    (a : k) (ha : a ^ p = a) : ∃ d : ℕ, d < p ∧ a = d := by
  let i := ZMod.castHom (dvd_refl p) k
  have hs : (X ^ p - X : (ZMod p)[X]).Splits := by
    simpa only [Nat.card_zmod] using splits_X_pow_nat_card_sub_X (K := ZMod p)
  have hr : a ∈ (Polynomial.map i (X ^ p - X)).roots := by
    rw [Polynomial.map_sub, Polynomial.map_pow, map_X,
      mem_roots (FiniteField.X_pow_card_sub_X_ne_zero k hprime.out.one_lt)]
    simp [IsRoot.def, ha]
  rw [hs.roots_map, Multiset.mem_map] at hr
  obtain ⟨z, _, hz⟩ := hr
  exact ⟨z.val, z.val_lt, by rw [← hz, ← map_natCast i, ZMod.natCast_zmod_val]⟩

/-- Every fixed element admits ordinary base-`p` truncations. This uses
neither completeness nor algebraic closedness of the residue field. -/
theorem exists_nat_approx_of_fixed [IsDomain R] [CharZero R]
    (hp : maximalIdeal R = Ideal.span {(p : R)}) (σ : R ≃+* R)
    (hσ : ∀ a, residue R (σ a) = residue R a ^ p) {x : R} (hx : σ x = x) (n : ℕ) :
    ∃ m : ℕ, m < p ^ n ∧ (p : R) ^ n ∣ x - m := by
  have : CharP (ResidueField R) p := by
    rw [CharP.charP_iff_prime_eq_zero hprime.out, ← map_natCast (residue R),
      residue_eq_zero_iff, hp]
    exact Ideal.mem_span_singleton_self _
  induction n generalizing x with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨d, hd, he⟩ := prime_field_digit (p := p) (residue R x) (by rw [← hσ, hx])
    have hdiv : (p : R) ∣ x - d := by
      rw [← Ideal.mem_span_singleton, ← hp, ← residue_eq_zero_iff, map_sub, map_natCast, he,
        sub_self]
    obtain ⟨y, hy⟩ := hdiv
    have hfix : σ y = y := by
      apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hprime.out.ne_zero : (p : R) ≠ 0)
      rw [← hy, ← map_natCast σ p, ← map_mul, ← hy, map_sub, hx, map_natCast]
    obtain ⟨m, hm, hm'⟩ := ih hfix
    refine ⟨d + p * m, ?_, ?_⟩
    · apply (Nat.add_lt_add_right hd (p * m)).trans_le
      rw [Nat.add_comm, ← Nat.mul_succ, pow_succ']
      exact Nat.mul_le_mul_left p hm
    · rw [Nat.cast_add, Nat.cast_mul, sub_add_eq_sub_sub, hy, ← mul_sub, pow_succ']
      exact mul_dvd_mul_left _ hm'

/-- Positive representatives can be taken between `1` and `p^n`, inclusive. -/
theorem exists_positive_nat_approx_of_fixed [IsDomain R] [CharZero R]
    (hp : maximalIdeal R = Ideal.span {(p : R)}) (σ : R ≃+* R)
    (hσ : ∀ a, residue R (σ a) = residue R a ^ p) {x : R} (hx : σ x = x) (n : ℕ) :
    ∃ m : ℕ, 0 < m ∧ m ≤ p ^ n ∧ (p : R) ^ n ∣ x - m := by
  obtain ⟨m, hm, hd⟩ := exists_nat_approx_of_fixed hp σ hσ hx n
  rcases Nat.eq_zero_or_pos m with rfl | h
  · refine ⟨p ^ n, pow_pos hprime.out.pos _, le_rfl, ?_⟩
    rw [Nat.cast_zero, sub_zero] at hd
    rw [Nat.cast_pow]
    exact dvd_sub hd (dvd_refl _)
  · exact ⟨m, h, hm.le, hd⟩

/-- The fixed ring is the `p`-adic closure of the positive integers. -/
theorem fixed_iff_positive_nat_approx [IsDomain R] [CharZero R]
    [IsHausdorff (maximalIdeal R) R] (hp : maximalIdeal R = Ideal.span {(p : R)})
    (σ : R ≃+* R) (hσ : ∀ a, residue R (σ a) = residue R a ^ p) (x : R) :
    σ x = x ↔ ∀ n : ℕ, ∃ m : ℕ, 0 < m ∧ (p : R) ^ n ∣ x - m := by
  constructor
  · intro hx n
    obtain ⟨m, hm, _, hd⟩ := exists_positive_nat_approx_of_fixed hp σ hσ hx n
    exact ⟨m, hm, hd⟩
  · intro h
    rw [IsHausdorff.eq_iff_smodEq (I := maximalIdeal R)]
    intro n
    obtain ⟨m, _, hd⟩ := h n
    have hd' := map_dvd σ hd
    rw [map_pow, map_natCast, map_sub, map_natCast] at hd'
    rw [smod_iff_dvd hp, ← sub_sub_sub_cancel_right (σ x) x (m : R)]
    exact dvd_sub hd' hd

end Fixed

end TorsionFields.Rigidity
