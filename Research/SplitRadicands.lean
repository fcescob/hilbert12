import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.RingTheory.Valuation.Basic

/-! Independent square classes and the Galois action on their square roots. -/

namespace TorsionFields.Rigidity.CM
open scoped Classical
open Finset

variable {ι F L : Type*} [Field F] [Field L] [Algebra F L] {a : ι → F} {b : ι → L}

/-- No nontrivial product of the radicands represents the trivial square class.
This condition rules out zero radicands as well. -/
def IndependentRadicands (a : ι → F) : Prop :=
  ∀ s : Finset ι, s.Nonempty → ¬ IsSquare (∏ i ∈ s, a i)

/-- For each radicand it suffices to find one integer-valued place with odd order
there and even orders on all the other radicands. -/
theorem independentRadicands_of_addValuation (v : ι → AddValuation F (WithTop ℤ))
    (hdiag : ∀ i, ∃ n : ℤ, v i (a i) = n ∧ Odd n)
    (hoff : ∀ i j, i ≠ j → ∃ n : ℤ, v i (a j) = n ∧ Even n) :
    IndependentRadicands a := by
  rintro s ⟨i, hi⟩ ⟨x, hx⟩
  have rest (t : Finset ι) (hit : i ∉ t) :
      ∃ n : ℤ, v i (∏ j ∈ t, a j) = n ∧ Even n := by
    induction t using Finset.induction_on with
    | empty => exact ⟨0, by simp, ⟨0, (zero_add _).symm⟩⟩
    | @insert j t hj ih =>
      obtain ⟨hij, hit⟩ := not_or.mp (mt mem_insert.mpr hit)
      obtain ⟨m, hm, em⟩ := hoff i j hij
      obtain ⟨n, hn, en⟩ := ih hit
      exact ⟨m + n, by rw [prod_insert hj, AddValuation.map_mul, hm, hn, WithTop.coe_add],
        em.add en⟩
  obtain ⟨m, hm, om⟩ := hdiag i
  obtain ⟨n, hn, en⟩ := rest (s.erase i) (notMem_erase i s)
  have he := congrArg (v i) hx
  rw [← mul_prod_erase s a hi, AddValuation.map_mul, hm, hn, ← WithTop.coe_add,
    AddValuation.map_mul] at he
  cases hv : v i x with
  | top => simp [hv] at he
  | coe k =>
    rw [hv, ← WithTop.coe_add, WithTop.coe_eq_coe] at he
    exact Int.not_even_iff_odd.mpr (om.add_even en) ⟨k, he⟩

private theorem root_image (σ : Gal(L/F)) {x y : L} {u : F}
    (hx : x ^ 2 = algebraMap F L u) (hy : y ^ 2 = algebraMap F L u) :
    σ x = y ∨ σ x = -y := by
  rw [← sq_eq_sq_iff_eq_or_eq_neg, ← map_pow, hx, σ.commutes, hy]

variable [IsGalois F L]

/-- Imposing that the roots in `s` be fixed still leaves every nonempty product
outside `s` movable. At the induction step the two products tested differ by
exactly the newly fixed root. -/
private theorem IndependentRadicands.move_prod (ha : IndependentRadicands a)
    (hb : ∀ i, b i ^ 2 = algebraMap F L (a i)) (s t : Finset ι)
    (ht : t.Nonempty) (hst : Disjoint s t) :
    ∃ σ : Gal(L/F), (∀ i ∈ s, σ (b i) = b i) ∧ σ (∏ j ∈ t, b j) ≠ ∏ j ∈ t, b j := by
  have hprod (u : Finset ι) : (∏ j ∈ u, b j) ^ 2 = algebraMap F L (∏ j ∈ u, a j) := by
    simp only [← prod_pow, hb, map_prod]
  induction s using Finset.induction_on generalizing t with
  | empty =>
    by_contra! h
    have fixed : ∀ σ : Gal(L/F), σ (∏ j ∈ t, b j) = ∏ j ∈ t, b j := fun σ =>
      h σ (by simp)
    obtain ⟨x, hx⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr fixed
    apply ha t ht
    refine ⟨x, (algebraMap F L).injective ?_⟩
    rw [← pow_two, map_pow, hx, hprod]
  | @insert i s his ih =>
    obtain ⟨hit, hst⟩ := disjoint_insert_left.mp hst
    obtain ⟨σ, hs, hσ⟩ := ih t ht hst
    by_cases h : σ (b i) = b i
    · exact ⟨σ, (forall_mem_insert _ _ _).mpr ⟨h, hs⟩, hσ⟩
    have hσi := (root_image σ (hb i) (hb i)).resolve_left h
    obtain ⟨τ, hr, hτ⟩ := ih (insert i t) (insert_nonempty _ _)
      (disjoint_insert_right.mpr ⟨his, hst⟩)
    rw [prod_insert hit, map_mul] at hτ
    by_cases h' : τ (b i) = b i
    · refine ⟨τ, (forall_mem_insert _ _ _).mpr ⟨h', hr⟩, fun he => hτ ?_⟩
      rw [h', he]
    have hτi := (root_image τ (hb i) (hb i)).resolve_left h'
    have hτt := (root_image τ (hprod t) (hprod t)).resolve_right fun he =>
      hτ (by rw [hτi, he, neg_mul_neg])
    refine ⟨σ * τ, (forall_mem_insert _ _ _).mpr ⟨?_, ?_⟩, ?_⟩
    · rw [AlgEquiv.mul_apply, hτi, map_neg, hσi, neg_neg]
    · intro j hj
      rw [AlgEquiv.mul_apply, hr j hj, hs j hj]
    · rwa [AlgEquiv.mul_apply, hτt]

/-- Any two choices of roots in a common Galois extension are conjugate over `F`.
The extension can in particular be an algebraic closure in characteristic zero. -/
theorem IndependentRadicands.exists_aut [Finite ι] (ha : IndependentRadicands a)
    (hb : ∀ i, b i ^ 2 = algebraMap F L (a i)) {c : ι → L}
    (hc : ∀ i, c i ^ 2 = algebraMap F L (a i)) :
    ∃ σ : Gal(L/F), ∀ i, σ (b i) = c i := by
  let _ := Fintype.ofFinite ι
  have aux (s : Finset ι) : ∃ σ : Gal(L/F), ∀ i ∈ s, σ (b i) = c i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨σ, hs⟩ := ih
      rcases root_image σ (hb i) (hc i) with h | h
      · exact ⟨σ, (forall_mem_insert _ _ _).mpr ⟨h, hs⟩⟩
      obtain ⟨τ, ht, hτ⟩ := ha.move_prod hb s {i} (singleton_nonempty i)
        (disjoint_singleton_right.mpr hi)
      rw [prod_singleton] at hτ
      have hτi := (root_image τ (hb i) (hb i)).resolve_left hτ
      refine ⟨σ * τ, (forall_mem_insert _ _ _).mpr ⟨?_, ?_⟩⟩
      · rw [AlgEquiv.mul_apply, hτi, map_neg, h, neg_neg]
      · intro j hj
        rw [AlgEquiv.mul_apply, ht j hj, hs j hj]
  obtain ⟨σ, hσ⟩ := aux univ
  exact ⟨σ, fun i => hσ i (mem_univ i)⟩

/-- The prescribed subset of square roots can be negated simultaneously, leaving
all remaining roots fixed. -/
theorem IndependentRadicands.exists_sign_change [Finite ι] (ha : IndependentRadicands a)
    (hb : ∀ i, b i ^ 2 = algebraMap F L (a i)) (S : Set ι) :
    ∃ σ : Gal(L/F), ∀ i, σ (b i) = if i ∈ S then -b i else b i := by
  apply ha.exists_aut hb (c := fun i => if i ∈ S then -b i else b i)
  intro i
  split <;> simp [hb]

end TorsionFields.Rigidity.CM
