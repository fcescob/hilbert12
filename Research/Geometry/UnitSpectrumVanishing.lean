import Research.Geometry.UnitSpectrumBase

/-! Laurent equations vanishing on the global units vanish modulo the
character equations of the identity component. -/
noncomputable section
namespace TorsionFields.Geometry.UnitSpectrum
open NumberField PrimeSpectrum TorsionFields.Rigidity.CM
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

private def unitChar (n : Weights K) : (𝓞 K)ˣ →* ℂ where
  toFun u := eval (coords u) (mon n)
  map_one' := by rw [eval_mon]; simp [character, coords]
  map_mul' u v := by
    simp only [eval_mon, character, coords, map_mul, mul_zpow, Finset.prod_mul_distrib,
      Units.val_mul]

/-- Equal characters on the units have the same monomial class: their
quotient is trivial on units, hence in particular torsion there. -/
private theorem mon_factors (K : Type) [Field K] [NumberField K] :
    Function.FactorsThrough (fun n => Ideal.Quotient.mk (equations K) (mon n))
      (unitChar (K := K)) := by
  intro n m h
  have hn : n - m ∈ rowLattice (allRows K) := by
    refine (mem_rowLattice_allRows_iff_isOfFinOrder _).mpr fun u => ?_
    have he : eval (coords u) (mon n) = eval (coords u) (mon m) := DFunLike.congr_fun h u
    rw [eval_mon, eval_mon] at he
    rw [← eval_unit, eval_mon, character_sub, Units.ext he, div_self']
    exact IsOfFinOrder.one
  have hm : mon (n - m) - 1 ∈ equations K := Ideal.subset_span ⟨_, hn, rfl⟩
  have he : mon (n - m) * mon m = mon n := by
    unfold mon
    rw [← map_mul]
    change mon (n - m + m) = mon n
    rw [sub_add_cancel]
  apply Ideal.Quotient.eq.mpr
  simpa only [sub_mul, he, one_mul] using (equations K).mul_mem_right (mon m) hm

/-- Dedekind independence lets us recover the monomial classes linearly
from the functions they induce on the units. -/
private theorem lift_characters (K : Type) [Field K] [NumberField K] :
    ∃ L : ((𝓞 K)ˣ → ℂ) →ₗ[ℂ] Laurent K ⧸ equations K,
      ∀ n : Weights K, L (unitChar n) = Ideal.Quotient.mk (equations K) (mon n) := by
  obtain ⟨g, hg⟩ := (Function.factorsThrough_iff _).mp (mon_factors K)
  let C := Finsupp.linearCombination ℂ (fun c : (𝓞 K)ˣ →* ℂ => (c : (𝓞 K)ˣ → ℂ))
  have hc : C.ker = ⊥ := LinearMap.ker_eq_bot.mpr
    (linearIndependent_iff_injective_finsuppLinearCombination.mp
      (linearIndependent_monoidHom (𝓞 K)ˣ ℂ))
  have hinv (c : (𝓞 K)ˣ →* ℂ) : C.leftInverse c = Finsupp.single c 1 := by
    simpa only [C, Finsupp.linearCombination_single, one_smul] using
      LinearMap.leftInverse_apply_of_inj hc (Finsupp.single c 1)
  refine ⟨(Finsupp.linearCombination ℂ g).comp C.leftInverse, fun n => ?_⟩
  rw [LinearMap.comp_apply, hinv, Finsupp.linearCombination_single, one_smul]
  exact (congrFun hg n).symm

theorem vanishingIdeal_le_equations (K : Type) [Field K] [NumberField K] :
    PrimeSpectrum.vanishingIdeal (Set.range (point (K := K))) ≤ equations K := by
  obtain ⟨L, hL⟩ := lift_characters K
  let E : Laurent K →ₐ[ℂ] ((𝓞 K)ˣ → ℂ) := AlgHom.pi fun u => eval (coords u)
  have he (f : Laurent K) : L (E f) = Ideal.Quotient.mkₐ ℂ (equations K) f := by
    induction f using AddMonoidAlgebra.induction_on with
    | of n => exact hL n
    | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
    | smul r f hf => rw [map_smul, map_smul, map_smul, hf]
  intro f hf
  have hzero : E f = 0 := by
    funext u
    exact RingHom.mem_ker.mp ((mem_vanishingIdeal _ _).mp hf (point u) ⟨u, rfl⟩)
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change Ideal.Quotient.mkₐ ℂ (equations K) f = 0
  rw [← he, hzero, map_zero]

#print axioms vanishingIdeal_le_equations
end TorsionFields.Geometry.UnitSpectrum
