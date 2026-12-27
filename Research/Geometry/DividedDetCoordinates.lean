import Research.Geometry.DividedDetFrobenius
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.Algebra.MvPolynomial.PDeriv

/-! Construction of the coordinate partials from a separating transcendence basis. -/

namespace TorsionFields.Geometry.DividedDet

open KaehlerDifferential MvPolynomial

section Extension

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]

/-- Transport a derivation along an algebra equivalence. -/
lemma exists_derivation_of_equiv (e : A ≃ₐ[R] B) (d : Derivation R A A) :
    ∃ d' : Derivation R B B, ∀ a, d' (e a) = e (d a) := by
  let f := e.toLinearMap ∘ₗ d.toLinearMap ∘ₗ e.symm.toLinearMap
  have hf (x : B) : f x = e (d (e.symm x)) := rfl
  have h (x y : B) : f (x * y) = x • f y + y • f x := by
    rw [hf, hf, hf, map_mul, Derivation.leibniz, map_add]
    simp only [smul_eq_mul, map_mul, AlgEquiv.apply_symm_apply]
  refine ⟨Derivation.mk' f h, fun a => ?_⟩
  rw [Derivation.coe_mk', hf, AlgEquiv.symm_apply_apply]

/-- The differentials of a formally étale algebra are obtained by base change,
so a derivation of the base extends to the algebra. -/
lemma exists_derivation_of_formallyEtale (B : Type*) [CommRing B] [Algebra R B]
    [Algebra A B] [IsScalarTower R A B] [Algebra.FormallyEtale A B] (d : Derivation R A A) :
    ∃ d' : Derivation R B B, ∀ a, d' (algebraMap A B a) = algebraMap A B (d a) := by
  let f := (Algebra.linearMap A B) ∘ₗ d.liftKaehlerDifferential
  let e := tensorKaehlerEquivOfFormallyEtale R A B
  refine ⟨((f.liftBaseChange B) ∘ₗ e.symm.toLinearMap).compDer (D R B), fun a => ?_⟩
  change f.liftBaseChange B (e.symm (D R B (algebraMap A B a))) = _
  rw [tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap, LinearMap.liftBaseChange_tmul, one_smul]
  change algebraMap A B (d.liftKaehlerDifferential (D R A a)) = _
  rw [Derivation.liftKaehlerDifferential_comp_D]

end Extension

open scoped IntermediateField.algebraAdjoinAdjoin
open IntermediateField

variable {ι K L : Type*} [Field K] [Field L] [Algebra K L] [DecidableEq ι] {t : ι → L}

/-- Construct the ordinary partial derivatives by transporting polynomial partials to
`K[t]`, then extending through the fraction field and the separable extension. -/
theorem exists_partials_of_separable (ht : AlgebraicIndependent K t)
    [Algebra.IsSeparable (adjoin K (Set.range t)) L] :
    ∃ d : ι → Derivation K L L, ∀ i j, d j (t i) = if i = j then 1 else 0 := by
  let A := Algebra.adjoin K (Set.range t)
  let F := adjoin K (Set.range t)
  have : Algebra.FormallyEtale A F := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors A)
  have : Algebra.FormallyEtale F L := Algebra.FormallyEtale.of_isSeparable F L
  have : Algebra.FormallyEtale A L := Algebra.FormallyEtale.comp A F L
  suffices h : ∀ j, ∃ d : Derivation K L L, ∀ i, d (t i) = if i = j then 1 else 0 by
    choose d hd using h
    exact ⟨d, fun i j => hd j i⟩
  intro j
  obtain ⟨d, hd⟩ := exists_derivation_of_equiv ht.aevalEquiv (pderiv j)
  obtain ⟨d', hd'⟩ := exists_derivation_of_formallyEtale L d
  refine ⟨d', fun i => ?_⟩
  have hi : algebraMap A L (ht.aevalEquiv (X i)) = t i := by
    rw [ht.algebraMap_aevalEquiv, aeval_X]
  rw [← hi, hd', hd]
  by_cases h : i = j
  · subst i; simp
  · rw [pderiv_X_of_ne h, map_zero, map_zero, ite_eq_right h]

/-- The special-fiber divided determinant is nonzero for every correction, with
no input about differential operators beyond the separating coordinates. -/
theorem exists_partials_divided_det_ne_zero [Fintype ι] (p : ℕ) [Fact p.Prime] [CharP L p]
    (ht : AlgebraicIndependent K t) [Algebra.IsSeparable (adjoin K (Set.range t)) L] :
    ∃ d : ι → Derivation K L L, (∀ i j, d j (t i) = if i = j then 1 else 0) ∧
      ∀ g : ι → L, (Matrix.diagonal (fun i => t i ^ (p - 1)) +
        Matrix.of fun i j => d j (g i)).det ≠ 0 := by
  obtain ⟨d, hd⟩ := exists_partials_of_separable ht
  exact ⟨d, hd, fun g => divided_det_ne_zero_of_separable p t g d hd⟩

#print axioms exists_partials_divided_det_ne_zero

end TorsionFields.Geometry.DividedDet
