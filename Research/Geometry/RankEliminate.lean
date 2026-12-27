import Research.Geometry.RankData
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-! Elimination of the first variable with a quadratic bound on total degree. -/
noncomputable section
namespace TorsionFields.Geometry.RankTest

section Sylvester
open Polynomial
variable {R : Type*} [CommRing R] [IsDomain R]

private lemma degreeLT_eq_zero_of_dvd {f : R[X]} (hf : f ≠ 0)
    (a : R[X]_f.natDegree) (ha : f ∣ a.val) : a = 0 := by
  apply Subtype.ext
  change a.val = 0
  by_contra hne
  have hle := degree_le_of_dvd ha hne
  rw [degree_eq_natDegree hf] at hle
  exact (mem_degreeLT.mp a.property).not_ge hle

/-- Over the coefficient domain, relative primality suffices: every relation
in the Sylvester kernel would force each multiplier to exceed its degree bound. -/
private lemma resultant_ne_zero_of_isRelPrime [DecompositionMonoid R[X]]
    {f g : R[X]} (hf : f ≠ 0) (hg : g ≠ 0) (h : IsRelPrime f g) : f.resultant g ≠ 0 := by
  intro hdet
  rw [resultant, ← toMatrix_sylvesterMap' f g le_rfl le_rfl] at hdet
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let B := ((degreeLT.basis R f.natDegree).prod (degreeLT.basis R g.natDegree)).reindex
    finSumFinEquiv
  obtain ⟨u, rfl⟩ := B.equivFun.surjective v
  rw [Module.Basis.equivFun_apply, LinearMap.toMatrix_mulVec_repr,
    ← Module.Basis.equivFun_apply, LinearEquiv.map_eq_zero_iff] at hv0
  have hu : f * u.2.val + g * u.1.val = 0 := congrArg Subtype.val hv0
  have h₁ : f ∣ u.1.val := h.dvd_of_dvd_mul_left <|
    (dvd_add_right (dvd_mul_right f u.2.val)).mp (hu.symm ▸ dvd_zero f)
  have h₂ : g ∣ u.2.val := h.symm.dvd_of_dvd_mul_left <|
    (dvd_add_left (dvd_mul_right g u.1.val)).mp (hu.symm ▸ dvd_zero g)
  have hz : u = 0 := Prod.ext (degreeLT_eq_zero_of_dvd hf _ h₁) (degreeLT_eq_zero_of_dvd hg _ h₂)
  exact hv (by rw [hz, map_zero])

end Sylvester

open MvPolynomial
variable {D : Type*} [Field D] {n L : ℕ}

private lemma totalDegree_resultant_le (f g : Polynomial (MvPolynomial (Fin n) D))
    (hf : ∀ i, (f.coeff i).totalDegree ≤ L) (hg : ∀ i, (g.coeff i).totalDegree ≤ L) :
    (f.resultant g).totalDegree ≤ (f.natDegree + g.natDegree) * L := by
  let M := f.sylvester g f.natDegree g.natDegree
  have hM : ∀ i j, (M i j).totalDegree ≤ L := by
    intro i j
    induction j using Fin.addCases <;>
      simp only [M, Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right] <;>
      split <;> first | apply hf | apply hg | simp
  rw [Polynomial.resultant, Matrix.det_apply]
  refine totalDegree_finsetSum_le fun σ _ => ?_
  rw [Units.smul_def]
  refine (totalDegree_smul_le _ _).trans ((totalDegree_finsetProd _ _).trans ?_)
  simpa only [Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul] using
    Finset.sum_le_card_nsmul Finset.univ (fun i => (M (σ i) i).totalDegree) L (fun i _ => hM _ _)

private lemma totalDegree_coeff_le {P : MvPolynomial (Fin (n+1)) D} (hP : P.totalDegree ≤ L)
    (i : ℕ) : ((finSuccEquiv D n P).coeff i).totalDegree ≤ L := by
  by_cases h : (finSuccEquiv D n P).coeff i = 0
  · simp [h]
  exact Nat.le_of_add_right_le ((totalDegree_coeff_finSuccEquiv_add_le P i h).trans hP)

/-- Project the common zeros of two relatively prime polynomials off coordinate zero.
The resulting equation is nontrivial and has total degree at most `2 * L^2`. -/
theorem eliminate {P Q : MvPolynomial (Fin (n+1)) D}
    (hP : P ≠ 0) (hQ : Q ≠ 0) (h : IsRelPrime P Q)
    (hPL : P.totalDegree ≤ L) (hQL : Q.totalDegree ≤ L) :
    ∃ F : MvPolynomial (Fin n) D, F ≠ 0 ∧ F.totalDegree ≤ 2 * L^2 ∧
      ∀ x : Fin (n+1) → D, eval x P = 0 → eval x Q = 0 → eval (fun j => x j.succ) F = 0 := by
  let e := finSuccEquiv D n
  have hp : e P ≠ 0 := EmbeddingLike.map_ne_zero_iff.mpr hP
  have hq : e Q ≠ 0 := EmbeddingLike.map_ne_zero_iff.mpr hQ
  suffices ∃ F : MvPolynomial (Fin n) D, F ≠ 0 ∧ F.totalDegree ≤ 2 * L^2 ∧
      ∃ a b, e P * a + e Q * b = Polynomial.C F by
    obtain ⟨F, hF, hFL, a, b, hab⟩ := this
    refine ⟨F, hF, hFL, ?_⟩
    intro x hPx hQx
    have hx := congrArg (fun p => Polynomial.eval (x 0) (Polynomial.map (eval (Fin.tail x)) p)) hab
    simp only [e, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, ← eval_eq_eval_mv_eval', Fin.cons_self_tail,
      hPx, hQx, zero_mul, zero_add] at hx
    exact hx.symm
  by_cases h0 : (e P).natDegree = 0
  · have hc := Polynomial.eq_C_of_natDegree_eq_zero h0
    refine ⟨(e P).coeff 0, fun hz => hp (hc.trans (Polynomial.C_eq_zero.mpr hz)),
      (totalDegree_coeff_le hPL 0).trans ?_, 1, 0, by simpa using hc⟩
    exact (Nat.le_self_pow (by decide : 2 ≠ 0) L).trans (Nat.le_mul_of_pos_left _ (by decide))
  have hrel : IsRelPrime (e P) (e Q) := by
    intro d hdP hdQ
    have hu : IsUnit (e.symm d) := h (by simpa using map_dvd e.symm hdP)
      (by simpa using map_dvd e.symm hdQ)
    simpa using hu.map e
  refine ⟨(e P).resultant (e Q), resultant_ne_zero_of_isRelPrime hp hq hrel, ?_, ?_⟩
  · refine (totalDegree_resultant_le _ _ (totalDegree_coeff_le hPL) (totalDegree_coeff_le hQL)).trans ?_
    rw [Nat.pow_two, ← Nat.mul_assoc, Nat.two_mul, natDegree_finSuccEquiv, natDegree_finSuccEquiv]
    exact Nat.mul_le_mul_right L (Nat.add_le_add ((degreeOf_le_totalDegree P 0).trans hPL)
      ((degreeOf_le_totalDegree Q 0).trans hQL))
  · obtain ⟨a, b, _, _, hab⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant (e P) (e Q)
      le_rfl le_rfl (Or.inl h0)
    exact ⟨a, b, hab⟩

#print axioms eliminate

end TorsionFields.Geometry.RankTest
