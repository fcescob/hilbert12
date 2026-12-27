import Research.Geometry.CoprimeLiftingDegree
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.FieldTheory.FinTrdeg

/-! Degree of a power map on a finitely generated field. -/
noncomputable section
namespace TorsionFields.Geometry.VerticalDegree
open CoprimeLifting Module MvPolynomial

section Polynomial
variable {ι k : Type*} [Fintype ι] [Field k] {Q : ℕ}

private def exponent (i : ι → Fin Q) : ι →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j ↦ i j

private lemma distinct {i j : ι → Fin Q} (h : i ≠ j) (u v : ι →₀ ℕ) :
    Q • u + exponent i ≠ Q • v + exponent j := by
  intro e
  apply h
  funext t
  apply Fin.ext
  have ht := congrArg (fun w : ι →₀ ℕ ↦ w t % Q) e
  simpa only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, exponent,
    Finsupp.coe_equivFunOnFinite_symm, Nat.mul_add_mod, Nat.mod_eq_of_lt (i t).isLt,
    Nat.mod_eq_of_lt (j t).isLt] using ht

private lemma coeff_other {i j : ι → Fin Q} (h : i ≠ j) (u : ι →₀ ℕ)
    (a : MvPolynomial ι k) :
    (expand Q a * monomial (exponent j) 1).coeff (Q • u + exponent i) = 0 := by
  classical
  induction a using MvPolynomial.induction_on' with
  | monomial v c =>
    rw [expand_monomial, monomial_mul_monomial, coeff_monomial, ite_eq_right (distinct h.symm v u)]
  | add a b ha hb =>
    rw [map_add (expand Q), add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ha, hb, add_zero]

/-- The basis consists of monomials with each exponent strictly below `Q`. -/
private lemma rank_expand (ι k : Type*) [Fintype ι] [Field k] (hQ : 0 < Q)
    {M : Type*} [AddCommGroup M] [Module (MvPolynomial ι k) M]
    (e : MvPolynomial ι k ≃+ M) (sm : ∀ a b, a • e b = e (expand Q a * b)) :
    finrank (MvPolynomial ι k) M = Q ^ Fintype.card ι := by
  classical
  let A := MvPolynomial ι k
  let v : (ι → Fin Q) → M := fun i ↦ e (monomial (exponent i) 1)
  have hi : LinearIndependent A v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    apply MvPolynomial.ext
    intro u
    simp only [v, sm, ← map_sum, map_eq_zero_iff e e.injective] at hg
    have he := congrArg (fun a : MvPolynomial ι k ↦ a.coeff (Q • u + exponent i)) hg
    rw [coeff_sum] at he
    rw [Finset.sum_eq_single i, coeff_mul_monomial, coeff_expand_smul _ hQ.ne', mul_one] at he
    · exact he
    · exact fun j _ h ↦ coeff_other h.symm u _
    · simp
  have hs : ⊤ ≤ Submodule.span A (Set.range v) := by
    intro a ha
    clear ha
    obtain ⟨a, rfl⟩ := e.surjective a
    induction a using MvPolynomial.induction_on' with
    | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | monomial u c =>
      let i : ι → Fin Q := fun t ↦ ⟨u t % Q, Nat.mod_lt _ hQ⟩
      let w : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm fun t ↦ u t / Q
      have hw : Q • w + exponent i = u := by
        ext t
        simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, w, exponent,
          Finsupp.coe_equivFunOnFinite_symm, i]
        exact (add_comm _ _).trans (Nat.mod_add_div _ _)
      have hm := Submodule.smul_mem (Submodule.span A (Set.range v)) (monomial w c)
        (Submodule.subset_span (Set.mem_range_self i))
      simpa only [v, sm, expand_monomial, monomial_mul_monomial, mul_one, hw] using hm
  rw [finrank_eq_card_basis (Basis.mk hi hs), Fintype.card_fun, Fintype.card_fin]

end Polynomial

private lemma fraction_degree {A B K L : Type*} [CommRing A] [CommRing B] [IsDomain B]
    [Field K] [Field L] [Algebra A K] [Algebra B L] [IsFractionRing A K] [IsFractionRing B L]
    {σ : A →+* B} (hi : Function.Injective σ) :
    fieldDegree (IsFractionRing.map hi : K →+* L) = @finrank A B _ _ σ.toModule := by
  let := σ.toAlgebra
  let := (IsFractionRing.map hi : K →+* L).toAlgebra
  let := ((algebraMap B L).comp σ).toAlgebra
  have : IsScalarTower A B L := .of_algebraMap_eq' rfl
  have : IsScalarTower A K L := .of_algebraMap_eq fun x ↦
    (IsLocalization.map_eq (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective σ hi) x).symm
  exact IsFractionRing.finrank_eq A K B L

open scoped IntermediateField.algebraAdjoinAdjoin

/-- Compute on a rational function field, then cancel the finite algebraic degree in the
commuting square. Neither a separable transcendence basis nor separability is needed. -/
theorem fieldDegree_pow (k : Type*) {L : Type*} [Field k] [Field L] [Algebra k L]
    [Algebra.EssFiniteType k L] (F : L →+* L) {Q : ℕ} (hF : ∀ a, F a = a ^ Q)
    (hfix : ∀ a, F (algebraMap k L a) = algebraMap k L a) :
    fieldDegree F = Q ^ (Algebra.trdeg k L).toNat := by
  have hQ : 0 < Q := Nat.pos_of_ne_zero fun h ↦ by
    have h0 := hF 0
    rw [map_zero, h, pow_zero] at h0
    exact zero_ne_one h0
  obtain ⟨s, hs⟩ := exists_finset_isTranscendenceBasis k L
  let x : s → L := (↑)
  let E := IntermediateField.adjoin k (Set.range x)
  have : Algebra.IsAlgebraic E L := hs.isAlgebraic_field
  have : Algebra.EssFiniteType E L := .of_comp k E L
  have : Module.Finite E L := Algebra.finite_of_essFiniteType_of_isAlgebraic
  let e := hs.1.aevalEquiv.toRingEquiv
  let : Algebra (MvPolynomial s k) E :=
    ((algebraMap (Algebra.adjoin k (Set.range x)) E).comp e.toRingHom).toAlgebra
  have : IsFractionRing (MvPolynomial s k) E := .of_ringEquiv_left e fun _ ↦ rfl
  let σ : MvPolynomial s k →+* MvPolynomial s k := (expand Q).toRingHom
  have hi : Function.Injective σ := expand_injective hQ
  let G : E →+* E := IsFractionRing.map hi
  let i := algebraMap E L
  have he : i.comp (algebraMap (MvPolynomial s k) E) = (aeval x).toRingHom :=
    RingHom.ext fun a ↦ hs.1.aevalEquiv_apply_coe a
  have hc : F.comp (aeval x).toRingHom = (aeval x).toRingHom.comp σ := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change F (aeval x (C a)) = aeval x (expand Q (C a))
      rw [expand_C, aeval_C, hfix]
    · intro j
      change F (aeval x (X j)) = aeval x (expand Q (X j))
      rw [expand_X, map_pow, hF]
  have comm : F.comp i = i.comp G := by
    apply IsFractionRing.ringHom_ext (A := MvPolynomial s k)
    intro a
    have hm : G (algebraMap (MvPolynomial s k) E a) = algebraMap (MvPolynomial s k) E (σ a) :=
      IsLocalization.map_eq (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective σ hi) a
    rw [← he] at hc
    rw [RingHom.comp_apply i G, hm]
    exact RingHom.congr_fun hc a
  have hd : fieldDegree G = Q ^ Fintype.card s := by
    refine (fraction_degree hi).trans ?_
    let : Module (MvPolynomial s k) (MvPolynomial s k) := σ.toModule
    exact rank_expand s k hQ (AddEquiv.refl _) (fun _ _ ↦ rfl)
  have hp : 0 < fieldDegree i := finrank_pos (R := E) (M := L)
  apply Nat.eq_of_mul_eq_mul_left hp
  rw [← fieldDegree_comp, comm, fieldDegree_comp, hd, ← hs.cardinalMk_eq_trdeg,
    Cardinal.mk_fintype, Cardinal.toNat_natCast, mul_comm]

#print axioms fieldDegree_pow
end TorsionFields.Geometry.VerticalDegree
