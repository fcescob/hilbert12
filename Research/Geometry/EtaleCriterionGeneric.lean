import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Unramified.Field

/-! A finite domain extension with separable fraction fields has a common
nonzero base annihilator for all its relative differentials. -/

namespace TorsionFields.Geometry.EtaleCriterion
open scoped nonZeroDivisors

variable (A B : Type*) [CommRing A] [CommRing B] [IsDomain A] [IsDomain B] [Algebra A B]
  [Module.Finite A B]

/-- Localize the Kähler module at the generic point of the source. Separability
kills it there, so finite generation gives a single nonzero annihilator. Integrality
ensures that this ideal meets the base nontrivially. -/
theorem exists_annihilator_of_separable (K L : Type*) [Field K] [Field L]
    [Algebra A K] [Algebra A L] [Algebra B L] [Algebra K L]
    [IsScalarTower A K L] [IsScalarTower A B L] [IsFractionRing A K] [IsFractionRing B L]
    [Algebra.IsSeparable K L] : ∃ a : A, a ≠ 0 ∧ ∀ ω : Ω[B⁄A], a • ω = 0 := by
  have : Algebra.FormallyUnramified A K := .of_isLocalization A⁰
  have : Algebra.FormallyUnramified K L := .of_isSeparable K L
  have : Algebra.FormallyUnramified A L := .comp A K L
  have ht : Module.IsTorsion B Ω[B⁄A] := by
    intro ω
    obtain ⟨b, hb, h⟩ := (IsLocalizedModule.subsingleton_iff B⁰
      (KaehlerDifferential.map A A B L)).mp inferInstance ω
    exact ⟨⟨b, hb⟩, h⟩
  obtain ⟨b, hb, hb'⟩ := Submodule.annihilator_top_inter_nonZeroDivisors ht
  have hne : (⊤ : Submodule B Ω[B⁄A]).annihilator ≠ ⊥ :=
    (Submodule.ne_bot_iff _).mpr ⟨b, hb, nonZeroDivisors.ne_zero hb'⟩
  obtain ⟨a, ha, ha'⟩ := (Submodule.ne_bot_iff _).mp (Ideal.under_ne_bot A hne)
  refine ⟨a, ha', fun ω => ?_⟩
  rw [← IsScalarTower.algebraMap_smul B]
  exact Submodule.mem_annihilator.mp ((Ideal.mem_under A _).mp ha) ω Submodule.mem_top

/-- In characteristic zero no separate choice of fraction fields or separability
hypothesis is needed. -/
theorem exists_annihilator_of_charZero [CharZero A] [FaithfulSMul A B] :
    ∃ a : A, a ≠ 0 ∧ ∀ ω : Ω[B⁄A], a • ω = 0 := by
  let := FractionRing.liftAlgebra A (FractionRing B)
  have : Algebra.IsAlgebraic (FractionRing A) (FractionRing B) :=
    isAlgebraic_of_isFractionRing A B _ _
  exact exists_annihilator_of_separable A B (FractionRing A) (FractionRing B)

#print axioms exists_annihilator_of_separable
#print axioms exists_annihilator_of_charZero
end TorsionFields.Geometry.EtaleCriterion
