import Mathlib.Algebra.GroupWithZero.Associated
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Data.Set.Card
import Mathlib.RingTheory.Ideal.Quotient.Basic

namespace TorsionFields.Geometry.BranchMass

universe u v

section Pullback

variable {A R : Type*} [CommRing A] [CommRing R] [IsDomain R]

/-- Contraction of principal powers at a ramified branch. No valuation on the
source is needed: the parameter is regular and the kernel modulo it is known. -/
theorem pow_succ_dvd_iff_pullback (f : A →+* R) {P q : A} {x : R} {e : ℕ}
    (hx : x ≠ 0) (he : 0 < e)
    (hker : RingHom.ker ((Ideal.Quotient.mk (Ideal.span {x})).comp f) = Ideal.span {q})
    (hq : Associated (f q) (x ^ e)) (n : ℕ) :
    q ^ (n + 1) ∣ P ↔ x ^ (e * n + 1) ∣ f P := by
  have hbase (Q : A) : q ∣ Q ↔ x ∣ f Q := by
    rw [← Ideal.mem_span_singleton, ← hker, RingHom.mem_ker, RingHom.comp_apply,
      Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  constructor
  · intro h
    have hmap := map_dvd f h
    rw [map_pow] at hmap
    refine dvd_trans (pow_dvd_pow x (show e * n + 1 ≤ e * (n + 1) by
      rw [Nat.mul_succ]; omega)) ?_
    rw [pow_mul]
    exact (pow_dvd_pow_of_dvd hq.symm.dvd _).trans hmap
  · induction n generalizing P with
    | zero => simpa using (hbase P).mpr
    | succ n ih =>
      intro h
      obtain ⟨Q, rfl⟩ := (hbase P).mpr ((dvd_pow_self x (Nat.succ_ne_zero _)).trans h)
      rw [pow_succ']
      apply mul_dvd_mul_left q ∘ ih
      rw [map_mul, (hq.mul_right (f Q)).dvd_iff_dvd_right, Nat.mul_succ,
        Nat.add_comm (e * n), Nat.add_assoc, pow_add,
        mul_dvd_mul_iff_left (pow_ne_zero _ hx)] at h
      exact h

/-- Cancel the actual Jacobian in the divided chain rule. -/
theorem pow_dvd_of_divided_chain {x J h h₀ : R} {p e : ℕ}
    (hJ : J ≠ 0) (hord : x ^ (e - 1) ∣ J) (hchain : h * J = J ^ p * h₀) :
    x ^ ((p - 1) * (e - 1)) ∣ h := by
  cases p with
  | zero => simp
  | succ p =>
    rw [Nat.succ_sub_one, Nat.mul_comm, pow_mul]
    refine (pow_dvd_pow_of_dvd hord p).trans ?_
    rw [← mul_dvd_mul_iff_right hJ, hchain, pow_succ]
    exact dvd_mul_right _ _

/-- `p / 2` in naturals is the ceiling of `(p - 1) / 2`, including at `p = 2`. -/
theorem pow_half_dvd_of_pullback (f : A →+* R) {P q : A} {x : R} {p e : ℕ}
    (hx : x ≠ 0) (he : 2 ≤ e)
    (hker : RingHom.ker ((Ideal.Quotient.mk (Ideal.span {x})).comp f) = Ideal.span {q})
    (hq : Associated (f q) (x ^ e)) (hP : x ^ ((p - 1) * (e - 1)) ∣ f P) :
    q ^ (p / 2) ∣ P := by
  cases hn : p / 2 with
  | zero => simp
  | succ n =>
    apply (pow_succ_dvd_iff_pullback f hx (by omega) hker hq n).mpr
    refine (pow_dvd_pow x ?_).trans hP
    calc
      e * n + 1 ≤ 2 * (e - 1) * n + (e - 1) :=
        Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (by omega)
      _ = (2 * n + 1) * (e - 1) := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_right_comm]
      _ ≤ (p - 1) * (e - 1) := Nat.mul_le_mul_right _ (by omega)

/-- The witness may live in a different local domain for each branch. Only the
integral domain property of this ring is used in the count. -/
def HasPullback (p : ℕ) (P q : A) : Prop :=
  ∃ (R : Type v) (_ : CommRing R), IsDomain R ∧
    ∃ (f : A →+* R) (x : R) (e : ℕ), x ≠ 0 ∧ 2 ≤ e ∧
      RingHom.ker ((Ideal.Quotient.mk (Ideal.span {x})).comp f) = Ideal.span {q} ∧
      Associated (f q) (x ^ e) ∧ x ^ ((p - 1) * (e - 1)) ∣ f P

theorem HasPullback.pow_half_dvd {p : ℕ} {P q : A} (h : HasPullback.{v} p P q) :
    q ^ (p / 2) ∣ P := by
  obtain ⟨R, _, _, f, x, e, hx, he, hker, hq, hP⟩ := h
  exact pow_half_dvd_of_pullback f hx he hker hq hP

theorem hasPullback_of_divided_chain {R : Type v} [CommRing R] [IsDomain R]
    (f : A →+* R) {P q : A} {x J h h₀ : R} {p e : ℕ}
    (hx : x ≠ 0) (he : 2 ≤ e)
    (hker : RingHom.ker ((Ideal.Quotient.mk (Ideal.span {x})).comp f) = Ideal.span {q})
    (hq : Associated (f q) (x ^ e)) (hJ : J ≠ 0) (hord : x ^ (e - 1) ∣ J)
    (hchain : h * J = J ^ p * h₀) (hdiv : h ∣ f P) : HasPullback.{v} p P q :=
  ⟨R, inferInstance, inferInstance, f, x, e, hx, he, hker, hq,
    (pow_dvd_of_divided_chain hJ hord hchain).trans hdiv⟩

end Pullback

section Count

open MvPolynomial

variable {ι α k : Type*} [Field k]

/-- Multiply distinct prime powers without assuming their principal ideals are
comaximal, which would generally be false in more than one variable. -/
theorem prod_pow_dvd {A : Type*} [CommRing A] [IsDomain A] {q : α → A}
    (hprime : ∀ i, Prime (q i)) (hsep : Pairwise fun i j => ¬ Associated (q i) (q j))
    (n : α → ℕ) (s : Finset α) {P : A} (hdvd : ∀ i ∈ s, q i ^ n i ∣ P) :
    (∏ i ∈ s, q i ^ n i) ∣ P := by
  classical
  induction s using Finset.induction_on generalizing P with
  | empty => simp
  | @insert a s ha ih =>
    obtain ⟨Q, rfl⟩ := hdvd a (Finset.mem_insert_self _ _)
    rw [Finset.prod_insert ha]
    apply mul_dvd_mul_left _ (ih _)
    intro i hi
    refine (hprime i).pow_dvd_of_dvd_mul_left _ ?_ (hdvd i (Finset.mem_insert_of_mem hi))
    intro h
    exact hsep (ne_of_mem_of_not_mem hi ha)
      ((hprime i).associated_of_dvd (hprime a) ((hprime i).dvd_of_dvd_pow h))

theorem totalDegree_pow_eq {q : MvPolynomial ι k} (hq : q ≠ 0) (n : ℕ) :
    (q ^ n).totalDegree = n * q.totalDegree := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, totalDegree_mul_of_isDomain (pow_ne_zero _ hq) hq, ih, Nat.succ_mul]

/-- Weighted degree bound for all the distinct prime powers at once. -/
theorem sum_le_totalDegree {q : α → MvPolynomial ι k} {P : MvPolynomial ι k}
    (hP : P ≠ 0) (hprime : ∀ i, Prime (q i))
    (hsep : Pairwise fun i j => ¬ Associated (q i) (q j))
    (n : α → ℕ) (s : Finset α) (hdvd : ∀ i ∈ s, q i ^ n i ∣ P) :
    ∑ i ∈ s, n i * (q i).totalDegree ≤ P.totalDegree := by
  classical
  refine le_trans ?_ (totalDegree_le_of_dvd_of_isDomain
    (prod_pow_dvd hprime hsep n s hdvd) hP)
  clear hdvd
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hn (i : α) := pow_ne_zero (n i) (hprime i).ne_zero
    rw [Finset.sum_insert ha, Finset.prod_insert ha, totalDegree_mul_of_isDomain (hn a)
      (Finset.prod_ne_zero_iff.mpr fun i _ => hn i), totalDegree_pow_eq (hprime a).ne_zero]
    exact Nat.add_le_add_left ih _

private theorem prime_degree_pos {q : MvPolynomial ι k} (hq : Prime q) :
    1 ≤ q.totalDegree := by
  by_contra! h
  have heq := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero (by omega : q.totalDegree ≤ 0))
  have hc : q.coeff 0 ≠ 0 := fun h0 => hq.ne_zero (heq.trans (by rw [h0, map_zero]))
  apply hq.not_isUnit
  rw [heq]
  exact (isUnit_iff_ne_zero.mpr hc).map C

/-- Simultaneous local ramification witnesses consume at least this much of the
actual polynomial's total degree. -/
theorem card_mul_half_le_totalDegree [Fintype α] {p : ℕ} {q : α → MvPolynomial ι k}
    {P : MvPolynomial ι k} (hP : P ≠ 0) (hprime : ∀ i, Prime (q i))
    (hsep : Pairwise fun i j => ¬ Associated (q i) (q j))
    (hpull : ∀ i, HasPullback.{v} p P (q i)) :
    Fintype.card α * (p / 2) ≤ P.totalDegree := by
  refine le_trans ?_ (sum_le_totalDegree hP hprime hsep (fun _ => p / 2) Finset.univ
    (fun i _ => (hpull i).pow_half_dvd))
  rw [← Finset.card_univ, ← Finset.sum_const_nat (f := fun _ : α => p / 2) (fun _ _ => rfl)]
  exact Finset.sum_le_sum fun i _ => Nat.le_mul_of_pos_right _ (prime_degree_pos (hprime i))

/-- A single `p > 4C + 1` is already enough for the sharp integral bound. -/
theorem card_le_twice [Fintype α] {p C : ℕ} {q : α → MvPolynomial ι k}
    {P : MvPolynomial ι k} (hp : 4 * C + 1 < p) (hP : P ≠ 0)
    (hdeg : P.totalDegree ≤ C * (p + 1)) (hprime : ∀ i, Prime (q i))
    (hsep : Pairwise fun i j => ¬ Associated (q i) (q j))
    (hpull : ∀ i, HasPullback.{v} p P (q i)) : Fintype.card α ≤ 2 * C := by
  by_contra! h
  have hmass := (Nat.mul_le_mul_right (p / 2) h).trans
    ((card_mul_half_le_totalDegree hP hprime hsep hpull).trans hdeg)
  have haux := Nat.mul_le_mul_left C (show p + 1 ≤ 2 * (p / 2) + 2 by omega)
  rw [Nat.succ_mul, Nat.mul_assoc] at hmass
  rw [Nat.mul_add C _ 2, Nat.mul_left_comm, Nat.mul_comm C 2] at haux
  omega

/-- All bad base indices form a finite set of size at most `2C`. The residue
field, global polynomial, reduced prime factors and local domains need only be
chosen simultaneously for each *finite* subfamily. -/
theorem finite_of_arbitrarily_large (ι : Type*) {bad : Set α} {C : ℕ}
    (hw : ∀ s : Finset α, ↑s ⊆ bad → ∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧
      ∃ (k : Type u) (_ : Field k) (P : MvPolynomial ι k) (q : s → MvPolynomial ι k),
        P ≠ 0 ∧ P.totalDegree ≤ C * (p + 1) ∧ (∀ i, Prime (q i)) ∧
        (Pairwise fun i j => ¬ Associated (q i) (q j)) ∧ ∀ i, HasPullback.{v} p P (q i)) :
    bad.Finite ∧ bad.ncard ≤ 2 * C := by
  have bound (s : Finset α) (hs : ↑s ⊆ bad) : s.card ≤ 2 * C := by
    obtain ⟨p, hp, k, _, P, q, hP, hdeg, hprime, hsep, hpull⟩ := hw s hs (4 * C + 2)
    rw [← Fintype.card_coe]
    exact card_le_twice (by omega) hP hdeg hprime hsep hpull
  have hfin : bad.Finite := by
    by_contra hinf
    obtain ⟨s, hs, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (2 * C + 1)
    exact (Nat.not_succ_le_self _) (hcard ▸ bound s hs)
  refine ⟨hfin, ?_⟩
  rw [Set.ncard_eq_toFinset_card _ hfin]
  exact bound _ (by rw [hfin.coe_toFinset])

end Count

#print axioms pow_succ_dvd_iff_pullback
#print axioms hasPullback_of_divided_chain
#print axioms sum_le_totalDegree
#print axioms finite_of_arbitrarily_large

end TorsionFields.Geometry.BranchMass
