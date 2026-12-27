import Research.Geometry.RankData
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Full column rank follows from nonvanishing on a sufficiently large box.
The row selection is independent of every local estimate used later. -/
noncomputable section
namespace TorsionFields.Geometry.RankTest
open MvPolynomial Matrix
open scoped Classical

variable {K : Type*} [Field K] {n r k L S : ℕ}

private def exponentVector (b : Box n L) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (b i).val)

private lemma exponentVector_injective : Function.Injective (exponentVector (n := n) (L := L)) := by
  intro a b h
  exact funext fun i => Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective h) i)

private def boxPolynomial (c : Box n L → K) : MvPolynomial (Fin n) K :=
  ∑ b, monomial (exponentVector b) (c b)

private lemma coeff_boxPolynomial (c : Box n L → K) (b : Box n L) :
    (boxPolynomial c).coeff (exponentVector b) = c b := by
  simp [boxPolynomial,coeff_monomial,exponentVector_injective.eq_iff]

private lemma totalDegree_boxPolynomial (c : Box n L → K) : (boxPolynomial c).totalDegree ≤ n*L := by
  refine totalDegree_finsetSum_le fun i _ => (totalDegree_monomial_le _ _).trans ?_
  rw [Finsupp.sum_fintype _ _ (by intros; rfl)]
  refine (Finset.sum_le_sum (g := fun _ => L) (fun j _ => (i j).isLt.le)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]

private lemma eval_boxPolynomial (c : Box n L → K) (x : Fin n → K) :
    eval x (boxPolynomial c) = ∑ b, c b * mon x b := by
  simp only [boxPolynomial,map_sum,eval_monomial]
  refine Finset.sum_congr rfl fun b _ => congrArg (c b * ·) ?_
  exact Finsupp.prod_fintype _ _ (fun i => pow_zero (x i))

private lemma exists_square_minor {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ K) (h : LinearIndependent K A.col) :
    ∃ a : κ → ι, (A.submatrix a id).det ≠ 0 := by
  obtain ⟨J,g,hg,he,hi⟩ := exists_linearIndependent' K A.row
  let : Finite J := Finite.of_injective _ hg
  let : Fintype J := Fintype.ofFinite _
  have he' : Fintype.card J = Module.finrank K (Submodule.span K (Set.range (A.row ∘ g))) :=
    linearIndependent_iff_card_eq_finrank_span.mp hi
  have hcard : Fintype.card κ = Fintype.card J := by
    rw [he',he,← rank_eq_finrank_span_row,rank_eq_finrank_span_cols]
    exact linearIndependent_iff_card_eq_finrank_span.mp h
  let e := Fintype.equivOfCardEq hcard
  let a := g ∘ e
  refine ⟨a,IsUnit.ne_zero ((isUnit_iff_isUnit_det _).mp ?_)⟩
  rw [← vecMul_injective_iff_isUnit,vecMul_injective_iff]
  exact hi.comp e e.injective

/-- Distinct monomials remain independent on a box which detects all
polynomials up to their common total-degree bound. -/
theorem exists_nonzero_minor (x : Fin r → Fin n → K)
    (h : ∀ P : MvPolynomial (Fin n) K, P.totalDegree ≤ n*L →
      (∀ w : Box r S, eval (boxPoint x w) P = 0) → P = 0) :
    ∃ u : Box n L → Box r S, (minor x u).det ≠ 0 := by
  let A : Matrix (Box r S) (Box n L) K := Matrix.of fun w b => mon (boxPoint x w) b
  suffices hi : LinearIndependent K A.col from exists_square_minor A hi
  apply Fintype.linearIndependent_iff.mpr
  intro c hc b
  have he := h (boxPolynomial c) (totalDegree_boxPolynomial c) fun w => by
    rw [eval_boxPolynomial]
    have hw := congrFun hc w
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hw
    exact hw
  rw [← coeff_boxPolynomial c b,he]
  rfl

/-- The order forced by one missing generator outgrows the archimedean bound.
The exponents were chosen to make the two estimates integral. -/
theorem order_gap {C s : ℕ} (hk : k < n) (hs : 2 ≤ s) (hc : 2*C*(n+1) < s) :
    C * degree n s ^ n * width n s * degree n s <
      precision n s * (degree n s ^ n - precision n s ^ k) := by
  let L := degree n s
  let R := L^n
  let M := precision n s
  have hp : 0 < s := by omega
  have hL : 0 < L := pow_pos hp _
  have hR : 0 < R := pow_pos hL _
  have hM : 0 < M := pow_pos hp _
  have hsmall : 2 * M^k ≤ R := by
    have h : (2*n+2)*k+2 ≤ 2*n*n := by nlinarith [Nat.mul_le_mul_left (2*n+2) hk]
    change 2 * (s^(2*n+2))^k ≤ (s^(2*n))^n
    rw [← pow_mul,← pow_mul,mul_comm]
    have hsq : 2 ≤ s^2 := by nlinarith
    exact (Nat.mul_le_mul_left _ hsq).trans ((pow_add s _ 2).symm.le.trans
      (Nat.pow_le_pow_right hp h))
  have hw : width n s ≤ (n+1)*s := by unfold width; nlinarith
  have hb : 2*C*width n s*L < M := calc
    _ ≤ 2*C*((n+1)*s)*L := Nat.mul_le_mul_right L (Nat.mul_le_mul_left _ hw)
    _ = 2*C*(n+1)*(s*L) := by ring
    _ < s*(s*L) := Nat.mul_lt_mul_of_pos_right hc (Nat.mul_pos hp hL)
    _ = M := by unfold M precision L degree; rw [pow_add]; ring
  have hhalf : R ≤ 2*(R - M^k) := by omega
  apply Nat.lt_of_mul_lt_mul_left (a := 2)
  change 2 * (C * R * width n s * L) < 2 * (M * (R - M^k))
  calc
    _ = (2*C*width n s*L)*R := by ring
    _ < M*R := Nat.mul_lt_mul_of_pos_right hb hR
    _ ≤ M*(2*(R - M^k)) := Nat.mul_le_mul_left M hhalf
    _ = _ := by ring

#print axioms exists_nonzero_minor
#print axioms order_gap
end TorsionFields.Geometry.RankTest
