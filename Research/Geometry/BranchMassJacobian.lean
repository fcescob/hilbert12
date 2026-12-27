import Research.Geometry.BranchMass
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.Norm.Defs
import Mathlib.Tactic.Ring

noncomputable section

namespace TorsionFields.Geometry.BranchMass

universe v

/-- Cayley–Hamilton for multiplication by `h`, with no domain hypothesis on
its algebra: every factor of the special chart is allowed. -/
theorem dvd_algebraMap_norm (A : Type*) {B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] [Module.Free A B] [Module.Finite A B] (h : B) :
    h ∣ algebraMap A B (Algebra.norm A h) := by
  classical
  let b := Module.Free.chooseBasis A B
  have hroot : (((Algebra.leftMulMatrix b h).charpoly).map (algebraMap A B)).IsRoot h := by
    rw [Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact Algebra.aeval_charpoly_leftMulMatrix b h
  rw [Algebra.norm_eq_matrix_det b, Matrix.det_eq_sign_charpoly_coeff, map_mul,
    ← Polynomial.coeff_map]
  exact dvd_mul_of_dvd_right hroot.dvd_coeff_zero _

open MvPolynomial

variable {ι k : Type*} [Field k] {R : Type v} [CommRing R] [Algebra k R]

/-- Columns are the pulled-back differentials of the target coordinates in the
source coordinate frame `D`. -/
def jacobian (f : MvPolynomial ι k →ₐ[k] R) (D : ι → Derivation k R R) : Matrix ι ι R :=
  Matrix.of fun i j => D i (f (X j))

theorem deriv_apply (f : MvPolynomial ι k →ₐ[k] R) (D : Derivation k R R)
    (t : ι) (hD : ∀ j, j ≠ t → D (f (X j)) = 0) (g : MvPolynomial ι k) :
    D (f g) = f (pderiv t g) * D (f (X t)) := by
  induction g using MvPolynomial.induction_on with
  | C a =>
    rw [pderiv_C, map_zero, zero_mul, ← MvPolynomial.algebraMap_eq, f.commutes,
      Derivation.map_algebraMap]
  | add g g' hg hg' => rw [map_add, map_add, map_add, map_add, hg, hg', add_mul]
  | mul_X g j hg =>
    rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hg, pderiv_mul,
      map_add, map_mul, map_mul]
    by_cases hj : j = t
    · subst j
      rw [pderiv_X_self, map_one]
      ring
    · rw [pderiv_X_of_ne hj, map_zero, hD j hj]
      ring

variable [Fintype ι] [DecidableEq ι]

/-- In coordinates `(x,F₂,…,F_d)` the Jacobian is the identity except for the
column of the remaining function. -/
theorem jacobian_det (f : MvPolynomial ι k →ₐ[k] R) (D : ι → Derivation k R R)
    (t : ι) (hD : ∀ i j, j ≠ t → D i (f (X j)) = if i = j then 1 else 0) :
    (jacobian f D).det = D t (f (X t)) := by
  have h : jacobian f D = (1 : Matrix ι ι R).updateCol t (fun i => D i (f (X t))) := by
    ext i j
    by_cases hj : j = t
    · subst j
      rw [Matrix.updateCol_self]
      rfl
    · rw [Matrix.updateCol_ne hj, Matrix.one_apply]
      exact hD i j hj
  rw [h, ← Matrix.cramer_apply, Matrix.cramer_one]
  rfl

variable [IsLocalRing R]

/-- Differentiate the branch equation. Tameness makes the leading factor a
unit, so there is no cancellation of the order `e - 1` term. -/
theorem jacobian_order (f : MvPolynomial ι k →ₐ[k] R) (D : ι → Derivation k R R)
    (t : ι) {x b : R} {e : ℕ} {g : MvPolynomial ι k}
    (hD : ∀ i j, j ≠ t → D i (f (X j)) = if i = j then 1 else 0) (hDx : D t x = 1)
    (hx : ¬ IsUnit x) (he : 0 < e) (htame : IsUnit (e : R))
    (hb : IsUnit b) (hfg : f g = b * x ^ e) (hdg : IsUnit (f (pderiv t g))) :
    Associated (jacobian f D).det (x ^ (e - 1)) := by
  have hd : D t (f g) = f (pderiv t g) * (jacobian f D).det := by
    rw [jacobian_det f D t hD]
    exact deriv_apply f (D t) t (fun j hj => by rw [hD t j hj, ite_eq_right hj.symm]) g
  have hu : IsUnit (b * (e : R) + x * D t b) := by
    have hh : IsUnit (b * (e : R) + x * D t b + -(x * D t b)) := by
      simpa using hb.mul htame
    refine (IsLocalRing.isUnit_or_isUnit_of_isUnit_add hh).resolve_right ?_
    intro h
    exact hx (isUnit_of_mul_isUnit_left (by simpa using h : IsUnit (x * D t b)))
  refine (associated_unit_mul_right _ _ hdg).trans ?_
  rw [← hd, hfg, Derivation.leibniz, Derivation.leibniz_pow, hDx, smul_eq_mul,
    smul_eq_mul, smul_eq_mul, mul_one, nsmul_eq_mul]
  have heq : x ^ e = x ^ (e - 1) * x := by rw [← pow_succ, Nat.sub_add_cancel he]
  rw [heq, show b * ((e : R) * x ^ (e - 1)) + x ^ (e - 1) * x * D t b =
    (b * (e : R) + x * D t b) * x ^ (e - 1) by ring]
  exact associated_unit_mul_left _ _ hu

omit [Fintype ι] [DecidableEq ι] in
/-- A nonzero partial derivative singles out the prime factor through the
witness: the cofactor is a local unit, even if `g` has split on reduction. -/
theorem factor_order (f : MvPolynomial ι k →ₐ[k] R) {t : ι} {x b : R} {e : ℕ}
    {q g : MvPolynomial ι k} (hx : ¬ IsUnit x) (he : 0 < e) (hb : IsUnit b)
    (hfg : f g = b * x ^ e) (hdg : IsUnit (f (pderiv t g)))
    (hker : RingHom.ker ((Ideal.Quotient.mk (Ideal.span {x})).comp f.toRingHom) =
      Ideal.span {q}) : Associated (f q) (x ^ e) := by
  have hcon (w : MvPolynomial ι k) : q ∣ w ↔ x ∣ f w := by
    rw [← Ideal.mem_span_singleton, ← hker, RingHom.mem_ker, RingHom.comp_apply,
      Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    rfl
  have hq : x ∣ f q := (hcon q).mp dvd_rfl
  have hg : q ∣ g := by
    rw [hcon, hfg]
    exact dvd_mul_of_dvd_right (dvd_pow_self _ he.ne') _
  obtain ⟨d, rfl⟩ := hg
  rw [pderiv_mul, map_add, map_mul, map_mul] at hdg
  have hd : IsUnit (f d) := isUnit_of_mul_isUnit_right
    ((IsLocalRing.isUnit_or_isUnit_of_isUnit_add hdg).resolve_right fun hu =>
      hx (isUnit_of_dvd_unit hq (isUnit_of_mul_isUnit_left hu)))
  refine (associated_mul_unit_right _ _ hd).trans ?_
  rw [← map_mul, hfg]
  exact associated_unit_mul_left _ _ hb

/-- Produce the counting witness directly from a finite free chart, an equation
for the reduced branch, source coordinate derivations and the matrix form of
the divided chain rule. `r` may localize the polynomial ring, and the norm
may be multiplied by a clearing factor in `r P`. -/
theorem hasPullback_of_chart {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Module.Free A B] [Module.Finite A B] [IsDomain R]
    (r : MvPolynomial ι k →+* A) (a : B →+* R) (f : MvPolynomial ι k →ₐ[k] R)
    (hf : ∀ w, f w = a (algebraMap A B (r w))) (D : ι → Derivation k R R)
    (t : ι) {x b : R} {p e : ℕ} [ExpChar R p] {q g P : MvPolynomial ι k}
    (hD : ∀ i j, j ≠ t → D i (f (X j)) = if i = j then 1 else 0) (hDx : D t x = 1)
    (hx : x ≠ 0) (hxu : ¬ IsUnit x) (he : 2 ≤ e) (htame : IsUnit (e : R))
    (hb : IsUnit b) (hfg : f g = b * x ^ e) (hdg : IsUnit (f (pderiv t g)))
    (hker : RingHom.ker ((Ideal.Quotient.mk (Ideal.span {x})).comp f.toRingHom) =
      Ideal.span {q})
    (H : Matrix ι ι B) (H₀ : Matrix ι ι R)
    (hchain : jacobian f D * a.mapMatrix H = H₀ * (frobenius R p).mapMatrix (jacobian f D))
    (hnorm : Algebra.norm A H.det ∣ r P) : HasPullback.{v} p P q := by
  have hq := factor_order f hxu (by omega) hb hfg hdg hker
  have hJ := jacobian_order f D t hD hDx hxu (by omega) htame hb hfg hdg
  have hdet := congrArg Matrix.det hchain
  rw [Matrix.det_mul, Matrix.det_mul, ← RingHom.map_det, ← RingHom.map_det,
    frobenius_def, mul_comm, mul_comm H₀.det] at hdet
  refine hasPullback_of_divided_chain f.toRingHom hx he hker hq
    (hJ.ne_zero_iff.mpr (pow_ne_zero _ hx)) hJ.symm.dvd hdet ?_
  change a H.det ∣ f P
  rw [hf]
  exact map_dvd a ((dvd_algebraMap_norm A H.det).trans (map_dvd (algebraMap A B) hnorm))

#print axioms dvd_algebraMap_norm
#print axioms jacobian_order
#print axioms hasPullback_of_chart

end TorsionFields.Geometry.BranchMass
