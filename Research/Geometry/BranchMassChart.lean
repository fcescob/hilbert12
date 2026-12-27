import Research.Geometry.BranchMassJacobian
import Research.Geometry.BranchMassKernel
import Mathlib.FieldTheory.Perfect
import Mathlib.Tactic.Choose

namespace TorsionFields.Geometry.BranchMass

open MvPolynomial

universe u v w w'

variable {ι α k : Type*} [Field k]

private theorem degree_pderiv_lt {P : MvPolynomial ι k} (hP : P.totalDegree ≠ 0) (i : ι) :
    (pderiv i P).totalDegree < P.totalDegree := by
  apply (Finset.sup_lt_iff (Nat.pos_of_ne_zero hP)).mpr
  intro d hd
  rw [mem_support_iff, coeff_pderiv] at hd
  have h := le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul hd))
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index rfl] at h
  exact h

section Perfect

variable (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]

/-- The only obstruction to seeing a polynomial by differentiation over a
perfect residue field is a Frobenius power. -/
theorem exists_pow_of_pderiv_eq_zero {P : MvPolynomial ι k} (h : ∀ i, pderiv i P = 0) :
    ∃ Q : MvPolynomial ι k, Q ^ p = P := by
  classical
  have hdvd (d : ι →₀ ℕ) (hd : d ∈ P.support) (i : ι) : p ∣ d i := by
    by_cases hz : d i = 0
    · rw [hz]; exact dvd_zero _
    have he := coeff_pderiv (i := i) P (d - Finsupp.single i 1)
    rw [h, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, tsub_add_cancel_of_le
      (Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero hz)), Finsupp.tsub_apply,
      Finsupp.single_eq_same, ← Nat.cast_succ, show (d i - 1).succ = d i by omega] at he
    exact (CharP.cast_eq_zero_iff k p _).mp
      ((mul_eq_zero.mp he.symm).resolve_left (mem_support_iff.mp hd))
  let root (d : ι →₀ ℕ) := Finsupp.mapRange (fun n => n / p) (Nat.zero_div p) d
  let c (d : ι →₀ ℕ) := (surjective_frobenius k p (P.coeff d)).choose
  refine ⟨∑ d ∈ P.support, monomial (root d) (c d), ?_⟩
  rw [sum_pow_char]
  refine Eq.trans (Finset.sum_congr rfl ?_) (support_sum_monomial_coeff P)
  intro d hd
  have hd' : p • root d = d := by
    ext i
    rw [Finsupp.smul_apply, nsmul_eq_mul, Finsupp.mapRange_apply]
    exact Nat.mul_div_cancel' (hdvd d hd i)
  have hc : c d ^ p = P.coeff d := (surjective_frobenius k p _).choose_spec
  rw [monomial_pow, hd', hc]

include p in
/-- Source coordinate derivations tangent to `(x)` prove independence of the
remaining coordinates modulo `x`. In positive characteristic a putative
minimal relation must be a `p`-th power, whose root is a smaller relation. -/
theorem algebraicIndependent_mod_of_deriv [DecidableEq ι] {R : Type*} [CommRing R]
    [Algebra k R] {x : R} (hx : Prime x) (z : ι → R) (D : ι → Derivation k R R)
    (hDx : ∀ i, D i x = 0) (hD : ∀ i j, D i (z j) = if i = j then 1 else 0) :
    AlgebraicIndependent k fun i => Ideal.Quotient.mk (Ideal.span {x}) (z i) := by
  apply algebraicIndependent_iff.mpr
  intro P hP
  have hdiv : x ∣ aeval z P := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
    exact (comp_aeval_apply z (Ideal.Quotient.mkₐ k (Ideal.span {x})) P).trans hP
  clear hP
  revert hdiv
  refine (measure (fun Q : MvPolynomial ι k => Q.totalDegree)).wf.induction
    (C := fun Q => x ∣ aeval z Q → Q = 0) P ?_
  intro Q ih hdiv
  by_cases hz : Q.totalDegree = 0
  · have heq := totalDegree_eq_zero_iff_eq_C.mp hz
    by_contra hn
    have hc : Q.coeff 0 ≠ 0 := fun h0 => hn (heq.trans (by rw [h0, map_zero]))
    rw [heq, aeval_C] at hdiv
    exact hx.not_isUnit (isUnit_of_dvd_unit hdiv ((isUnit_iff_ne_zero.mpr hc).map _))
  have hpartial (i : ι) : pderiv i Q = 0 := by
    apply ih _ (degree_pderiv_lt hz i)
    have he := deriv_apply (aeval z) (D i) i (fun j hj => by
      rw [aeval_X, hD i j, ite_eq_right hj.symm]) Q
    rw [aeval_X, hD i i, ite_eq_left rfl, mul_one] at he
    obtain ⟨a, ha⟩ := hdiv
    rw [← he, ha, Derivation.leibniz, hDx, smul_zero, add_zero, smul_eq_mul]
    exact dvd_mul_right _ _
  obtain ⟨V, rfl⟩ := exists_pow_of_pderiv_eq_zero p hpartial
  have hp := Fact.out (p := p.Prime)
  have hn : V ≠ 0 := by
    intro h
    rw [h, zero_pow hp.ne_zero, totalDegree_zero] at hz
    exact hz rfl
  have hlt : V.totalDegree < (V ^ p).totalDegree := by
    rw [totalDegree_pow_eq hn] at hz ⊢
    have hpos : 0 < V.totalDegree := Nat.pos_of_ne_zero fun hv => hz (by rw [hv, Nat.mul_zero])
    simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hpos
  rw [map_pow] at hdiv
  rw [ih V hlt (hx.dvd_of_dvd_pow hdiv), zero_pow hp.ne_zero]

end Perfect

variable [Fintype ι] [DecidableEq ι]

/-- A smooth source witness for `g i`, with no chosen irreducible factor and no
assumption on the kernel of the coordinate map. The target frame matrix `H` is
common to the witnesses, but local parameters and derivatives may all vary. -/
def HasChartPoint {B : Type*} [CommRing B] (p : ℕ) (s : MvPolynomial ι k →+* B)
    (H : Matrix ι ι B) (g : α → MvPolynomial ι k) (i : α) : Prop :=
  ∃ (R : Type v) (_ : CommRing R) (_ : IsDomain R) (_ : IsLocalRing R) (_ : Algebra k R)
    (_ : ExpChar R p) (a : B →+* R) (f : MvPolynomial ι k →ₐ[k] R)
    (D : ι → Derivation k R R) (t : ι) (x b : R) (e : ℕ) (H₀ : Matrix ι ι R),
    (∀ w, f w = a (s w)) ∧ Prime x ∧ 2 ≤ e ∧ IsUnit (e : R) ∧ IsUnit b ∧
    f (g i) = b * x ^ e ∧ IsUnit (f (pderiv t (g i))) ∧
    (∀ j, i ≠ j → IsUnit (f (g j))) ∧
    (∀ j, D j x = if j = t then 1 else 0) ∧
    (∀ l j, j ≠ t → D l (f (X j)) = if l = j then 1 else 0) ∧
    jacobian f D * a.mapMatrix H = H₀ * (frobenius R p).mapMatrix (jacobian f D)

/-- Select the actual prime factors, using avoidance at each point to separate
them even if the reduced equations individually become reducible. -/
theorem pullbacks_of_chart_points {p : ℕ} [Fact p.Prime] [CharP k p] [PerfectRing k p]
    {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] [Module.Free A B] [Module.Finite A B]
    (r : MvPolynomial ι k →+* A) (H : Matrix ι ι B) (g : α → MvPolynomial ι k)
    {P : MvPolynomial ι k} (hnorm : Algebra.norm A H.det ∣ r P)
    (hpoint : ∀ i, HasChartPoint.{v} p ((algebraMap A B).comp r) H g i) :
    ∃ q : α → MvPolynomial ι k, (∀ i, Prime (q i)) ∧ (∀ i, q i ∣ g i) ∧
      (Pairwise fun i j => ¬ Associated (q i) (q j)) ∧ ∀ i, HasPullback.{v} p P (q i) := by
  have h (i : α) : ∃ q, Prime q ∧ q ∣ g i ∧ (∀ j, i ≠ j → ¬ q ∣ g j) ∧
      HasPullback.{v} p P q := by
    obtain ⟨R, _, _, _, _, _, a, f, D, t, x, b, e, H₀, hf, hx, he, htame, hb,
      hfg, hdg, havoid, hDx, hD, hchain⟩ := hpoint i
    have hind := algebraicIndependent_mod_of_deriv p hx
      (fun j : {j // j ≠ t} => f (X j.val)) (fun l => D l.val)
      (fun l => by rw [hDx, ite_eq_right l.property]) (fun l j => by
        rw [hD l.val j.val j.property]; simp [Subtype.ext_iff])
    obtain ⟨q, hq, hd, havoid', hker⟩ := exists_prime_factor f t hx hb (by omega) hfg hind
    refine ⟨q, hq, hd, fun j hij => havoid' _ (havoid j hij), ?_⟩
    exact hasPullback_of_chart r a f hf D t hD (by rw [hDx, ite_eq_left rfl])
      hx.ne_zero hx.not_isUnit he htame hb hfg hdg hker H H₀ hchain hnorm
  choose q hq hd hsep hpull using h
  exact ⟨q, hq, hd, fun i j hij hassoc => hsep i j hij (hassoc.dvd.trans (hd j)), hpull⟩

/-- The chart version of the uniform branch count. A different perfect residue
field, finite free chart and family of local rings may be used for every list
and every lower bound on the residue characteristic. -/
theorem finite_of_chart_points (ι : Type*) [Fintype ι] [DecidableEq ι]
    {bad : Set α} {C : ℕ}
    (hw : ∀ t : Finset α, ↑t ⊆ bad → ∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧ p.Prime ∧
      ∃ (k : Type u) (_ : Field k) (_ : CharP k p) (_ : PerfectRing k p)
        (A : Type w) (B : Type w') (_ : CommRing A) (_ : CommRing B) (_ : Algebra A B)
        (_ : Module.Free A B) (_ : Module.Finite A B) (r : MvPolynomial ι k →+* A)
        (H : Matrix ι ι B) (P : MvPolynomial ι k) (g : t → MvPolynomial ι k),
        P ≠ 0 ∧ P.totalDegree ≤ C * (p + 1) ∧ Algebra.norm A H.det ∣ r P ∧
        ∀ i, HasChartPoint.{v} p ((algebraMap A B).comp r) H g i) :
    bad.Finite ∧ bad.ncard ≤ 2 * C := by
  apply finite_of_arbitrarily_large.{u, v} ι
  intro t ht N
  obtain ⟨p, hp, hp', k, _, _, _, A, B, _, _, _, _, _, r, H, P, g, hP, hdeg,
    hnorm, hpoint⟩ := hw t ht N
  have : Fact p.Prime := ⟨hp'⟩
  obtain ⟨q, hq, _, hsep, hpull⟩ := pullbacks_of_chart_points r H g hnorm hpoint
  exact ⟨p, hp, k, inferInstance, P, q, hP, hdeg, hq, hsep, hpull⟩

#print axioms algebraicIndependent_mod_of_deriv
#print axioms pullbacks_of_chart_points
#print axioms finite_of_chart_points

end TorsionFields.Geometry.BranchMass
