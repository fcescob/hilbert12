import Research.Geometry.MissingBase
import Mathlib.FieldTheory.LinearDisjoint

/-! The fields cut out by independent cyclic coordinates of a finite Artin quotient. -/

noncomputable section
namespace TorsionFields.Geometry.Missing
open IntermediateField

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
  {E L : IntermediateField K ℂ}

/-- Surjectivity on the idèles fixing `L` forces disjointness even when `L/K` is infinite. -/
theorem linearDisjoint_of_recKOn {G : Type} [Group G]
    (hE : E ≤ KAb K) (hL : L ≤ KAb K) [FiniteDimensional K E]
    (e : Gal((restrict hE)/K) ≃* G)
    (h : ∀ z : G, ∃ u : IdeleGroup K, Fixes (recK K u) L ∧ e (recKOn hE u) = z) :
    E.LinearDisjoint L := by
  have hinter : E ⊓ L ≤ ⊥ := by
    apply (le_iff_recK_fixes (inf_le_left.trans hE) bot_le).mpr
    intro u _ x hx
    obtain ⟨v, hv, he⟩ := h (e (recKOn hE u))
    let y : restrict hE := ⟨x, (mem_restrict hE x).mpr hx.1⟩
    rw [← recKOn_apply hE u y, ← e.injective he, recKOn_apply]
    exact hv x hx.2
  have : IsAbelianGalois K E := IsAbelianGalois.of_algHom (inclusion hE)
  have : IsAbelianGalois K L := IsAbelianGalois.of_algHom (inclusion hL)
  have : Algebra.IsIntegral K L.toSubalgebra := inferInstanceAs (Algebra.IsIntegral K L)
  apply linearDisjoint_iff'.mpr
  apply Subalgebra.LinearDisjoint.of_linearDisjoint_finite_right
  intro B hB fin
  let F := Algebra.IsAlgebraic.toIntermediateField B
  have : FiniteDimensional K F := fin
  have hf : F ≤ L := hB
  exact linearDisjoint_iff'.mp (IntermediateField.LinearDisjoint.of_inf_eq_bot
    (show E ⊓ F = ⊥ from bot_unique ((inf_le_inf_left E hf).trans hinter)))

variable {t n : ℕ} [Fact t.Prime]

omit [NumberField K] in
/-- The fixed fields of the coordinate kernels generate the whole extension. This also
covers `n = 0`, when there are no coordinates and the extension is trivial. -/
theorem cyclic_layers [FiniteDimensional K E] [IsGalois K E] (e : Gal(E/K) ≃* V t n) :
    ∃ F : Fin n → IntermediateField K ℂ,
      (∀ i, Module.finrank K (F i) = t ∧ IsGalois K (F i) ∧ IsCyclic Gal((F i)/K)) ∧
      (⨆ i, F i) = E ∧ Module.finrank K E = t ^ n := by
  have cardC : Nat.card (C t) = t := by
    change Nat.card (ZMod t) = t
    rw [Nat.card_eq_fintype_card, ZMod.card]
  let f (i : Fin n) : Gal(E/K) →* C t := (Pi.evalMonoidHom (fun _ : Fin n ↦ C t) i).comp e.toMonoidHom
  let D (i : Fin n) := fixedField (f i).ker
  refine ⟨fun i ↦ lift (D i), ?_, ?_, ?_⟩
  · intro i
    have surj : Function.Surjective (f i) := fun z ↦
      ⟨e.symm (fun _ ↦ z), congrFun (e.apply_symm_apply (fun _ ↦ z)) i⟩
    let a := liftAlgEquiv (D i)
    have gal : IsGalois K (lift (D i)) := IsGalois.of_algEquiv a
    have : FiniteDimensional K (lift (D i)) := Module.Finite.equiv a.toLinearEquiv
    let b : Gal((lift (D i))/K) ≃* C t := a.autCongr.symm.trans
      ((IsGalois.normalAutEquivQuotient (f i).ker).symm.trans
        (QuotientGroup.quotientKerEquivOfSurjective (f i) surj))
    have card := (Nat.card_congr b.toEquiv).trans cardC
    exact ⟨(IsGalois.card_aut_eq_finrank K _).symm.trans card, gal, isCyclic_of_prime_card card⟩
  · have hfix : (⨆ i, D i).fixingSubgroup = ⊥ := by
      apply bot_unique
      intro σ hσ
      change σ = 1
      apply e.injective
      rw [map_one]
      funext i
      have hi := fixingSubgroup_le (le_iSup D i) hσ
      rw [show D i = fixedField (f i).ker from rfl, fixingSubgroup_fixedField] at hi
      exact hi
    have htop : (⨆ i, D i) = ⊤ := by
      rw [← IsGalois.fixedField_fixingSubgroup (⨆ i, D i), hfix, fixedField_bot]
    change (⨆ i, (D i).map E.val) = E
    rw [← IntermediateField.map_iSup, htop]
    exact lift_top K E
  · rw [← IsGalois.card_aut_eq_finrank, Nat.card_congr e.toEquiv]
    change Nat.card (Fin n → C t) = t ^ n
    rw [Nat.card_fun, cardC, Nat.card_fin]

/-- A full quotient on the stabilizer of `L` gives a linearly disjoint compositum of
`n` cyclic degree-`t` extensions, with its Galois group taken over the original field. -/
theorem layers_of_recKOn (hE : E ≤ KAb K) (hL : L ≤ KAb K) [FiniteDimensional K E]
    (e : Gal((restrict hE)/K) ≃* V t n)
    (h : ∀ z : V t n, ∃ u : IdeleGroup K, Fixes (recK K u) L ∧ e (recKOn hE u) = z) :
    IsGalois K E ∧ Nonempty (Gal(E/K) ≃* V t n) ∧ E.LinearDisjoint L ∧
      ∃ F : Fin n → IntermediateField K ℂ,
        (∀ i, Module.finrank K (F i) = t ∧ IsGalois K (F i) ∧ IsCyclic Gal((F i)/K)) ∧
        (⨆ i, F i) = E ∧ Module.finrank K E = t ^ n := by
  have : IsAbelianGalois K E := IsAbelianGalois.of_algHom (inclusion hE)
  let a := (restrictAlgEquiv hE).autCongr.trans e
  exact ⟨inferInstance, ⟨a⟩, linearDisjoint_of_recKOn hE hL e h, cyclic_layers a⟩

#print axioms linearDisjoint_of_recKOn
#print axioms cyclic_layers
#print axioms layers_of_recKOn
end TorsionFields.Geometry.Missing
