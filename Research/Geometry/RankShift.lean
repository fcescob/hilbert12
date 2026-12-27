import Research.Geometry.RankData
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! Multiplicative translates of polynomials on a jointly independent array. -/

noncomputable section
namespace TorsionFields.Geometry.RankTest
open MvPolynomial UniqueFactorizationMonoid
open scoped Classical

variable {D : Type*} [Field D] {n r S : ℕ}
  {x : Fin r → Fin n → D} {P : MvPolynomial (Fin n) D}

theorem Independent.boxPoint_ne_zero (hx : Independent x) (v : Box r S) (j : Fin n) :
    boxPoint x v j ≠ 0 := by
  unfold boxPoint word
  exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hx.ne_zero i j)

/-- Extending exponents by zero proves independence for any coordinate subarray. -/
theorem Independent.project_of_injective {m : ℕ} (hx : Independent x)
    {e : Fin m → Fin n} (he : Function.Injective e) :
    Independent (fun i k => x i (e k)) where
  ne_zero i k := hx.ne_zero i (e k)
  eq_zero a ha := by
    let b : Fin r → Fin n → ℤ := fun i => Function.extend e (a i) 0
    have hb : b = 0 := by
      apply hx.eq_zero
      refine Eq.trans (Finset.prod_congr rfl fun i _ => ?_) ha
      symm
      apply Fintype.prod_of_injective e he
      · intro k hk
        rw [show b i k = 0 from Function.extend_apply' (f := e) (a i) 0 k hk, zpow_zero]
      · intro k
        rw [show b i (e k) = a i k from he.extend_apply (a i) 0 k]
    funext i k
    simpa [b, he.extend_apply] using congrFun (congrFun hb i) (e k)

/-- Forgetting any one coordinate preserves joint independence. -/
theorem Independent.project {x : Fin r → Fin (n + 1) → D} (hx : Independent x)
    (j : Fin (n + 1)) : Independent (fun i k => x i (j.succAbove k)) :=
  hx.project_of_injective Fin.succAbove_right_injective

/-- Among polynomials vanishing on the box, one of minimal degree has no variable factor. -/
theorem Independent.strip (hx : Independent x) (hP : P ≠ 0)
    (hv : ∀ u : Box r S, eval (boxPoint x u) P = 0) :
    ∃ Q : MvPolynomial (Fin n) D, Q ≠ 0 ∧ Q.totalDegree ≤ P.totalDegree ∧
      (∀ j, ¬ X j ∣ Q) ∧ ∀ u : Box r S, eval (boxPoint x u) Q = 0 := by
  let good (k : ℕ) := ∃ Q : MvPolynomial (Fin n) D, Q ≠ 0 ∧ Q.totalDegree = k ∧
    ∀ u : Box r S, eval (boxPoint x u) Q = 0
  have h : ∃ k, good k := ⟨_, P, hP, rfl, hv⟩
  obtain ⟨Q, hQ, hd, he⟩ := Nat.find_spec h
  refine ⟨Q, hQ, hd.le.trans (Nat.find_min' h ⟨P, hP, rfl, hv⟩), ?_, he⟩
  rintro j ⟨R, rfl⟩
  have hR := (mul_ne_zero_iff.mp hQ).2
  have hmin : Nat.find h ≤ R.totalDegree := by
    refine Nat.find_min' h ⟨R, hR, rfl, fun u => ?_⟩
    have hu := he u
    rw [map_mul, eval_X] at hu
    exact (mul_eq_zero.mp hu).resolve_left (hx.boxPoint_ne_zero u j)
  rw [totalDegree_mul_of_isDomain (X_ne_zero _) hR, totalDegree_X] at hd
  omega

private def translateHom (y : Fin n → D) : MvPolynomial (Fin n) D →+* MvPolynomial (Fin n) D :=
  eval₂Hom C (fun j => C (y j) * X j)

/-- Multiplicative translation, substituting `y j * X j` for each variable. -/
def translate (P : MvPolynomial (Fin n) D) (y : Fin n → D) := translateHom y P

theorem eval_translate (P : MvPolynomial (Fin n) D) (y z : Fin n → D) :
    eval z (translate P y) = eval (fun j => y j * z j) P := by
  have he : (eval z).comp (translateHom y) = eval (fun j => y j * z j) := by
    apply MvPolynomial.ringHom_ext <;> intro i <;> simp [translateHom]
  exact DFunLike.congr_fun he P

private theorem translateHom_comp {y z : Fin n → D} (h : ∀ j, y j * z j = 1) :
    (translateHom z).comp (translateHom y) = RingHom.id _ := by
  apply MvPolynomial.ringHom_ext
  · intro c; simp [translateHom]
  · intro j; simp [translateHom, ← mul_assoc, ← map_mul, h]

/-- On the torus the inverse substitution rescales by the reciprocal coordinates. -/
def translateEquiv (y : Fin n → D) (hy : ∀ j, y j ≠ 0) :
    MvPolynomial (Fin n) D ≃+* MvPolynomial (Fin n) D :=
  RingEquiv.ofRingHom (translateHom y) (translateHom (fun j => (y j)⁻¹))
    (translateHom_comp fun j => inv_mul_cancel₀ (hy j))
    (translateHom_comp fun j => mul_inv_cancel₀ (hy j))

theorem translateEquiv_apply (y : Fin n → D) (hy : ∀ j, y j ≠ 0)
    (P : MvPolynomial (Fin n) D) : translateEquiv y hy P = translate P y := rfl

theorem translate_ne_zero {y : Fin n → D} (hP : P ≠ 0) (hy : ∀ j, y j ≠ 0) :
    translate P y ≠ 0 :=
  (translateEquiv y hy).map_ne_zero_iff.mpr hP

private def weight (a : Fin n →₀ ℕ) (y : Fin n → D) := a.prod fun j k => y j ^ k

private theorem translate_monomial (a : Fin n →₀ ℕ) (c : D) (y : Fin n → D) :
    translate (monomial a c) y = monomial a (c * weight a y) := by
  rw [translate, translateHom, eval₂Hom_monomial]
  simp only [mul_pow, Finsupp.prod_mul]
  rw [monomial_eq]
  simp only [weight, Finsupp.prod, map_mul, mul_assoc, map_prod, map_pow]

private theorem coeff_translate (P : MvPolynomial (Fin n) D) (y : Fin n → D) (a : Fin n →₀ ℕ) :
    (translate P y).coeff a = P.coeff a * weight a y := by
  induction P using MvPolynomial.induction_on' with
  | monomial b c =>
    rw [translate_monomial, coeff_monomial, coeff_monomial]
    by_cases h : b = a <;> simp [h]
  | add P Q hp hq =>
    rw [show translate (P + Q) y = translate P y + translate Q y from map_add (translateHom y) P Q]
    simp [hp, hq, add_mul]

theorem totalDegree_translate_le (P : MvPolynomial (Fin n) D) (y : Fin n → D) :
    (translate P y).totalDegree ≤ P.totalDegree := by
  apply totalDegree_le_of_support_subset
  intro a ha
  rw [mem_support_iff, coeff_translate] at ha
  exact mem_support_iff.mpr (mul_ne_zero_iff.mp ha).1

theorem totalDegree_translate (P : MvPolynomial (Fin n) D) {y : Fin n → D}
    (hy : ∀ j, y j ≠ 0) : (translate P y).totalDegree = P.totalDegree := by
  apply le_antisymm (totalDegree_translate_le P y)
  have he : translate (translate P y) (fun j => (y j)⁻¹) = P :=
    (translateEquiv y hy).symm_apply_apply P
  have h := totalDegree_translate_le (translate P y) (fun j => (y j)⁻¹)
  rwa [he] at h

private theorem weight_box (x : Fin r → Fin n → D) (a : Fin n →₀ ℕ) (v : Box r S) :
    weight a (boxPoint x v) = ∏ i, ∏ j, x i j ^ ((v i).val * a j) := by
  rw [weight, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [boxPoint, word, ← Finset.prod_pow, ← pow_mul]
  exact Finset.prod_comm

private theorem Independent.weight_ne_zero (hx : Independent x) (a : Fin n →₀ ℕ)
    (v : Box r S) : weight a (boxPoint x v) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (hx.boxPoint_ne_zero v j)

/-- A ratio of distinct monomial characters separates the points of the box. -/
private theorem Independent.weight_ratio_injective (hx : Independent x) {a b : Fin n →₀ ℕ}
    (hab : a ≠ b) {v w : Box r S}
    (h : weight a (boxPoint x v) / weight b (boxPoint x v) =
      weight a (boxPoint x w) / weight b (boxPoint x w)) : v = w := by
  let rel : Fin r → Fin n → ℤ := fun i j =>
    ((v i).val - (w i).val : ℤ) * ((a j : ℤ) - b j)
  have hpow (i : Fin r) (j : Fin n) : x i j ^ rel i j =
      (x i j ^ ((v i).val * a j) / x i j ^ ((v i).val * b j)) /
      (x i j ^ ((w i).val * a j) / x i j ^ ((w i).val * b j)) := by
    rw [show rel i j = _ from sub_mul ((v i).val : ℤ) ((w i).val : ℤ) ((a j : ℤ) - b j)]
    simp only [mul_sub, zpow_sub₀ (hx.ne_zero i j), ← Int.natCast_mul, zpow_natCast]
  have hz : rel = 0 := by
    apply hx.eq_zero
    simp only [hpow, Finset.prod_div_distrib, ← weight_box]
    rw [h, div_self (div_ne_zero (hx.weight_ne_zero a w) (hx.weight_ne_zero b w))]
  obtain ⟨j, hj⟩ := not_forall.mp (mt Finsupp.ext hab)
  funext i
  have hmul := congrFun (congrFun hz i) j
  change ((v i).val - (w i).val : ℤ) * ((a j : ℤ) - b j) = 0 at hmul
  have hj' : (a j : ℤ) - b j ≠ 0 := sub_ne_zero.mpr (mt Int.ofNat_inj.mp hj)
  exact Fin.ext (Int.ofNat_inj.mp (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hj')))

private theorem irreducible_degree_pos (hP : Irreducible P) : 0 < P.totalDegree := by
  apply Nat.pos_of_ne_zero
  intro h
  have hc := totalDegree_eq_zero_iff_eq_C.mp h
  have h0 : P.coeff 0 ≠ 0 := by
    intro hz
    exact hP.ne_zero (hc.trans (by rw [hz, map_zero]))
  exact hP.not_isUnit (hc.symm ▸ (isUnit_iff_ne_zero.mpr h0).map C)

private theorem two_terms (hP : Irreducible P) (hX : ∀ j, ¬ X j ∣ P) :
    ∃ a ∈ P.support, ∃ b ∈ P.support, a ≠ b := by
  obtain ⟨a, ha⟩ := support_nonempty.mpr hP.ne_zero
  by_contra hn
  have hs : P.support = {a} := by
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨ha, fun b hb => ?_⟩
    exact by_contradiction fun h => hn ⟨a, ha, b, hb, Ne.symm h⟩
  have hm := P.as_sum
  rw [hs, Finset.sum_singleton] at hm
  have hz : a = 0 := by
    apply Finsupp.ext
    intro j
    by_contra hj
    exact hX j (hm.symm ▸ X_dvd_monomial.mpr (Or.inr hj))
  rw [hz] at hm
  exact (irreducible_degree_pos hP).ne' (totalDegree_eq_zero_iff_eq_C.mpr hm)

/-- A nonmonomial irreducible polynomial cannot have associated translates at distinct points. -/
private theorem Independent.eq_of_associated (hx : Independent x) (hP : Irreducible P)
    (hX : ∀ j, ¬ X j ∣ P) {v w : Box r S}
    (h : Associated (translate P (boxPoint x v)) (translate P (boxPoint x w))) : v = w := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨c, _, hc⟩ := (dvd_C_iff_exists (one_ne_zero : (1 : D) ≠ 0)).mp u.isUnit.dvd
  rw [hc, mul_comm] at hu
  have hw (a : Fin n →₀ ℕ) (ha : a ∈ P.support) :
      weight a (boxPoint x v) * c = weight a (boxPoint x w) := by
    have he := congrArg (fun Q : MvPolynomial (Fin n) D => Q.coeff a) hu
    rw [coeff_C_mul, coeff_translate, coeff_translate, mul_comm c, mul_assoc] at he
    exact mul_left_cancel₀ (mem_support_iff.mp ha) he
  obtain ⟨a, ha, b, hb, hab⟩ := two_terms hP hX
  apply hx.weight_ratio_injective hab
  apply (div_eq_div_iff (hx.weight_ne_zero b v) (hx.weight_ne_zero b w)).mpr
  rw [← hw a ha, ← hw b hb]
  ac_rfl

private theorem card_factors_le (hP : P ≠ 0) : (factors P).card ≤ P.totalDegree := by
  have hd := (factors_prod hP).dvd
  refine le_trans ?_ (totalDegree_le_of_dvd_of_isDomain hd hP)
  have h0 := ne_zero_of_dvd_ne_zero hP hd
  have hi : ∀ Q ∈ factors P, Irreducible Q := irreducible_of_factor
  clear hd
  revert h0 hi
  induction factors P using Multiset.induction_on with
  | empty => simp
  | cons Q s ih =>
    intro h0 hi
    rw [Multiset.prod_cons, mul_ne_zero_iff] at h0
    have hQ := irreducible_degree_pos (hi Q (Multiset.mem_cons_self _ _))
    have hs := ih h0.2 (fun R hR => hi R (Multiset.mem_cons_of_mem hR))
    rw [Multiset.card_cons, Multiset.prod_cons, totalDegree_mul_of_isDomain h0.1 h0.2]
    omega

private abbrev Factor (P : MvPolynomial (Fin n) D) := ↥((factors P).toFinset)

private theorem bad_shift_pair (hP : P ≠ 0) {y : Fin n → D} (hy : ∀ j, y j ≠ 0)
    (h : ¬ IsRelPrime P (translate P y)) :
    ∃ ab : Factor P × Factor P, Associated (translate ab.1.val y) ab.2.val := by
  let e := translateEquiv y hy
  by_contra hn
  apply h
  refine (isRelPrime_iff_no_prime_factors hP).mpr ?_
  intro d hd hd' hp
  obtain ⟨b, hb, hdb⟩ := exists_mem_factors_of_dvd hP hp.irreducible hd
  have hdiv : e.symm d ∣ P := by
    change d ∣ e P at hd'
    simpa using map_dvd e.symm hd'
  obtain ⟨a, ha, hda⟩ := exists_mem_factors_of_dvd hP (hp.irreducible.map e.symm) hdiv
  have he : Associated d (e a) := by simpa using hda.map e
  exact hn ⟨(⟨a, Multiset.mem_toFinset.mpr ha⟩, ⟨b, Multiset.mem_toFinset.mpr hb⟩),
    he.symm.trans hdb⟩

/-- Each bad shift gives an ordered pair of irreducible factors. No pair occurs twice. -/
theorem Independent.exists_shift (hx : Independent x) (hP : P ≠ 0) (hX : ∀ j, ¬ X j ∣ P)
    (hdeg : P.totalDegree ^ 2 < S ^ r) :
    ∃ v : Box r S, IsRelPrime P (translate P (boxPoint x v)) := by
  by_contra hn
  have hpairs (v : Box r S) := bad_shift_pair hP (hx.boxPoint_ne_zero v) (fun h => hn ⟨v, h⟩)
  let f (v : Box r S) := Classical.choose (hpairs v)
  have hf (v : Box r S) : Associated (translate (f v).1.val (boxPoint x v)) (f v).2.val :=
    Classical.choose_spec (hpairs v)
  have hi : Function.Injective f := by
    intro v w h
    have hv := hf v
    rw [h] at hv
    have ha := Multiset.mem_toFinset.mp (f w).1.property
    exact hx.eq_of_associated (irreducible_of_factor _ ha)
      (fun j hj => hX j (hj.trans (dvd_of_mem_factors ha))) (hv.trans (hf w).symm)
  have hc : Fintype.card (Factor P) ≤ P.totalDegree := by
    exact (Fintype.card_coe (factors P).toFinset).le.trans
      ((Multiset.toFinset_card_le _).trans (card_factors_le hP))
  have hle := Fintype.card_le_of_injective f hi
  rw [card_box, Fintype.card_prod, ← pow_two] at hle
  exact hdeg.not_ge (hle.trans (Nat.pow_le_pow_left hc _))

#print axioms Independent.project
#print axioms Independent.strip
#print axioms eval_translate
#print axioms translate_ne_zero
#print axioms totalDegree_translate_le
#print axioms totalDegree_translate
#print axioms Independent.exists_shift

end TorsionFields.Geometry.RankTest
