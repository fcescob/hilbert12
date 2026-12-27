import Research.Geometry.DerivationFreePolynomial
import Research.Geometry.EtaleCriterion

/-! Over a polynomial localization in characteristic zero it is enough to lift
the coordinate derivations on the individual variables. -/

namespace TorsionFields.Geometry.EtaleCriterion

open MvPolynomial DerivationFree

variable {k σ A B : Type*} [Field k] [CommRing A] [CommRing B]
  [Algebra (MvPolynomial σ k) A] (S : Submonoid (MvPolynomial σ k)) [IsLocalization S A]
  [Algebra k A] [IsScalarTower k (MvPolynomial σ k) A]
  [Algebra A B] [Algebra k B] [IsScalarTower k A B]

include S in
/-- Agreement over the variables propagates through polynomials and then through
all denominators of the localization. -/
theorem compatible_of_variables (D : Derivation k A A) (δ : Derivation k B B)
    (h : ∀ j, δ (algebraMap A B (algebraMap (MvPolynomial σ k) A (X j))) =
      algebraMap A B (D (algebraMap (MvPolynomial σ k) A (X j)))) (a : A) :
    δ (algebraMap A B a) = algebraMap A B (D a) := by
  have hp (p : MvPolynomial σ k) : δ (algebraMap A B (algebraMap (MvPolynomial σ k) A p)) =
      algebraMap A B (D (algebraMap (MvPolynomial σ k) A p)) := by
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply k (MvPolynomial σ k) A,
        ← IsScalarTower.algebraMap_apply k A B, Derivation.map_algebraMap,
        Derivation.map_algebraMap, map_zero]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p j hp => simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, h, hp]
  obtain ⟨⟨p, q⟩, hpq⟩ := IsLocalization.surj S a
  change a * algebraMap (MvPolynomial σ k) A q.val = algebraMap (MvPolynomial σ k) A p at hpq
  have he := hp p
  rw [← hpq] at he
  simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, hp q.val] at he
  exact ((IsLocalization.map_units A q).map (algebraMap A B)).mul_left_cancel (add_left_cancel he)

include S in
/-- A finite domain over any localization of a characteristic-zero polynomial
ring is étale if each partial derivative can be lifted on the coordinates.
The lifts need not be assumed to commute. -/
theorem etale_of_coordinate_derivations [CharZero k] [IsDomain B] [Module.Finite A B]
    [DecidableEq σ] (δ : σ → Derivation k B B)
    (hδ : ∀ i j, δ i (algebraMap A B (algebraMap (MvPolynomial σ k) A (X j))) =
      if j = i then 1 else 0) : Algebra.Etale A B := by
  have he (i : σ) (a : A) : δ i (algebraMap A B a) =
      algebraMap A B (localizedPDeriv S i a) := by
    refine compatible_of_variables S _ _ (fun j => ?_) a
    rw [hδ, localizedPDeriv_algebraMap]
    split
    · subst j; rw [pderiv_X_self, map_one, map_one]
    · rename_i hne; rw [pderiv_X_of_ne hne, map_zero, map_zero]
  have hs := differentialSimple_localizedPDeriv (A := A) S
  have hi := injective_of_derivations (fun i => localizedPDeriv S i) hs δ he
  have : IsDomain A := Function.Injective.isDomain _ hi
  have : CharZero A := Algebra.charZero_of_charZero k A
  exact etale_of_charZero (fun i => localizedPDeriv S i) hs δ he

#print axioms etale_of_coordinate_derivations
end TorsionFields.Geometry.EtaleCriterion
