import Research.Cubic
import Research.Concrete

/-! Three literal integer arguments, with one multiplier for the whole orbit.
No approximations of the cubic roots enter the calculation. -/
noncomputable section
namespace TorsionFields.RayWave.Concrete
open IntermediateField
open scoped Classical

variable {C : Code} (h : Prefix Cubic.packet C)

lemma small_index (i : ℕ) : i ∈ ({0,1,2} : Finset ℕ) ↔ i < 3 := by
  simp only [Finset.mem_insert,Finset.mem_singleton]; omega

include h

lemma mark_spec (σ : Gal(ℂ/Five.K)) {j : ZMod 3} (hj : Five.shiftIndex σ = j) :
    C.Mark (C.support Five.good_x Five.L) (C.phases Five.good_x Five.L (σ.restrictNormal Five.L))
      (mark j) := by
  have hp : Cubic.Prefix C := h.packet
  rw [Cubic.support_eq hp]
  refine ⟨(mark_le j).1,fun i hi => ?_,fun i hi hd => ?_⟩
  · have hl := (small_index i).mp hi
    rw [Code.Hit,Code.residue,h.digits i hl _ _ (Cubic.phases_eq hp σ hj i hl),h.primes i hl]
    exact mark_hit i hl j
  · have hl := h.rest i (le_of_not_gt fun h' => hi ((small_index i).mpr h'))
    exact ((not_lt_of_ge (Nat.le_of_dvd (mark_le j).1 hd)) ((mark_le j).2.trans hl)).elim

lemma step_spec (σ : Gal(ℂ/Five.K)) (hj : Five.shiftIndex σ = 1) :
    C.Multiplier (C.support Five.good_x Five.L)
      (C.phases Five.good_x Five.L (σ.restrictNormal Five.L)) step := by
  have hp : Cubic.Prefix C := h.packet
  rw [Cubic.support_eq hp]
  refine ⟨by decide,fun i hi => ?_,fun i hd => ?_⟩
  · have hl := (small_index i).mp hi
    rw [← ZMod.natCast_zmod_val (C.encode i _).val,ZMod.natCast_eq_natCast_iff,
      h.digits i hl _ _ (Cubic.phases_eq hp σ hj i hl),mul_one,h.primes i hl]
    exact (step_hit i hl).1
  · exfalso
    by_cases hl : i < 3
    · rw [h.primes i hl] at hd
      exact (step_hit i hl).2 hd
    exact (not_lt_of_ge (Nat.le_of_dvd (by decide : 0 < step) hd))
      ((show step < 10^23 by decide).trans (h.rest i (le_of_not_gt hl)))

lemma sample_eq (j : ZMod 3) : C.wave Five.X₀ (mark j) =
    (64 + 24 * Five.rootAt j / (Five.u : ℂ)) / (480^2 * (3*4060)^5) := by
  obtain ⟨σ,hj⟩ := Five.frobIndex_surjective Five.finrank_L j
  exact Cubic.wave_eq h.packet σ hj (mark_spec h σ hj)

lemma mark_field (j : ZMod 3) : Five.K⟮C.wave Five.X₀ (mark j)⟯ = Five.L := by
  obtain ⟨σ,hj⟩ := Five.frobIndex_surjective Five.finrank_L j
  rw [show Five.X₀ = algebraMap Five.K ℂ Five.x from rfl,
    C.wave_eq Five.good_x Five.L (mark_spec h σ hj),C.exactField]

lemma sample_step (j : ZMod 3) :
    C.wave Five.X₀ (↑(step * mark j : ℕ)) = C.wave Five.X₀ (mark (j+1)) := by
  obtain ⟨σ,hj⟩ := Five.frobIndex_surjective Five.finrank_L j
  obtain ⟨τ,hτ⟩ := Five.frobIndex_surjective Five.finrank_L 1
  have hs : Five.shiftIndex (τ * σ) = j + 1 := by rw [Five.frobIndex_mul,hτ,hj,add_comm]
  refine (C.translate Five.good_x Five.L (mark_spec h σ hj) (step_spec h τ hτ)).trans ?_
  let r : Gal(ℂ/Five.K) →* Gal(Five.L/Five.K) := AlgEquiv.restrictNormalHom Five.L
  rw [show τ.restrictNormal Five.L * σ.restrictNormal Five.L = r (τ * σ) from (map_mul r τ σ).symm]
  exact (C.wave_eq Five.good_x Five.L (mark_spec h (τ*σ) hs)).symm

lemma mark_normal : ∃ y : Five.L, (y : ℂ) = C.wave Five.X₀ (mark 0) ∧ CompletelyNormal Five.L y := by
  have h0 : Five.shiftIndex 1 = 0 := by
    have he := Five.frobIndex_mul 1 1
    rw [mul_one] at he
    exact add_left_cancel ((add_zero (Five.shiftIndex 1)).trans he) |>.symm
  have hv := C.wave_eq Five.good_x Five.L (mark_spec h 1 h0)
  change C.wave Five.X₀ (mark 0) = C.value Five.good_x Five.L
    ((AlgEquiv.restrictNormalHom Five.L : Gal(ℂ/Five.K) →* Gal(Five.L/Five.K)) 1) at hv
  rw [map_one] at hv
  exact ⟨⟨_,C.value_mem Five.good_x Five.L 1⟩,hv.symm,C.normal Five.good_x Five.L⟩

omit h in
theorem integer_cubic : ∃ C : Code, Prefix Cubic.packet C ∧
    (∃ y : Five.L, (y : ℂ) = C.wave Five.X₀ (mark 0) ∧ CompletelyNormal Five.L y) ∧
    ∀ j : ZMod 3,
      C.wave Five.X₀ (mark j) = (64 + 24 * Five.rootAt j / (Five.u : ℂ)) / (480^2 * (3*4060)^5) ∧
      Five.K⟮C.wave Five.X₀ (mark j)⟯ = Five.L ∧
      C.wave Five.X₀ (↑(step * mark j : ℕ)) = C.wave Five.X₀ (mark (j+1)) := by
  obtain ⟨D,hD⟩ := exists_prefix Cubic.packet (fun _ => rfl)
  exact ⟨D,hD,mark_normal hD,fun j => ⟨sample_eq hD j,mark_field hD j,sample_step hD j⟩⟩

#print axioms integer_cubic
end TorsionFields.RayWave.Concrete
