import Lib.Shimura.ArcExtension

/- Adapted from AxiomMath/erh-totally-real, New/Derivatives/Vacuum/ProjectiveVacuumSection.lean:
   isolate the translation argument from the vacuum-specific construction. -/

noncomputable section

open CategoryTheory AlgebraicGeometry New New.Variety

namespace ERH.VacuumDescent.CubicalFibreModel

variable {V : Type} [FinComplexSpace V] {A : Over (Spec (CommRingCat.of ℂ))} [IsAbelianScheme A]
  {I : Type} {M : LineBundle A.left I} (u : Uniformisation A V) {B : RealComplexForm V}
  {χ : V → ℂ} {a : V → I → ℂ}

local notation "t" => atGeneric (O := ℂ) u.expMap

/-- Over the complex field a lift of each dual translation suffices to realize
 every theta function as the exact evaluation of an algebraic section. -/
theorem thetaSpace_le_range_of_lifts (h : HasThetaCoords u.lattice t M B χ a)
    [IsPosRiemann B]
    (lifts : ∀ v ∈ RealComplexForm.dualLattice (L := u.lattice) B,
      ∃ Φ : Module.End ℂ (M.H0 ℂ), IsTranslationLift M (u.expMap v) Φ) :
    RealComplexForm.thetaSpace (L := u.lattice) χ B ≤ (thetaEval h).range := by
  obtain ⟨i, hi⟩ := (h.hasFieldCoords 0).exists_ne_zero
  let s := coordSection h.isLinearSystem i
  have hs : thetaEval h s = fun z ↦ a z i := thetaEval_coordSection h i
  have hn : (fun z ↦ a z i) ≠ 0 := ne_of_apply_ne (fun g ↦ g 0) hi
  refine h.isAppellHumbert.thetaSpace_le_of_thetaShift_mem (h.mem_thetaSpace i) hn _ ?_
  intro v hv
  obtain ⟨Φ, hΦ⟩ := lifts v hv
  obtain ⟨c, hc⟩ := exists_thetaEval_eq_smul_thetaShift u h v Φ hΦ
  have hc' := hc s
  rw [hs] at hc'
  have hne : c ≠ 0 := by
    intro h0
    rw [h0, zero_smul, ← map_zero (thetaEval h)] at hc'
    have he := (thetaEval_injective u h) hc'
    have hz := hΦ.injective (he.trans (map_zero Φ).symm)
    exact hn (hs.symm.trans (hz ▸ map_zero (thetaEval h)))
  refine ⟨c⁻¹ • Φ s, ?_⟩
  rw [map_smul, hc', inv_smul_smul₀ hne]

end ERH.VacuumDescent.CubicalFibreModel
