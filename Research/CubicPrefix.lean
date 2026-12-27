import Research.System
import Universal.Example

noncomputable section
namespace TorsionFields.RayWave.Cubic
open Finset
open Five (K L x X₀ block good_x finrank_L)
open scoped Classical

/-- The order-five word with one designated cubic frequency. -/
def packet (a : ZMod 3) : Packet :=
  ⟨5, by decide, (0, fun j => ⟨block, if j = 0 then a else 0⟩)⟩

lemma width (a : ZMod 3) : (packet a).width = 480 := rfl

def Prefix (C : Code) := ∀ i : ℕ, i < 3 → C.packet i = packet i

/-- Prescribing the three packets leaves the lower bounds on all primes free. -/
theorem prefix_exists_for (lower : ℕ → ℕ) : ∃ C : Code, Prefix C ∧ StrictMono C.prime ∧
    (∀ i, lower i < C.prime i) ∧ (∀ i, C.prime i ≡ 1 [MOD (C.packet i).width]) := by
  obtain ⟨D⟩ := codes_exist
  let stream (i : ℕ) := if i < 3 then packet i else D.packet (i - 3)
  have hs : Function.Surjective stream := by
    intro P
    obtain ⟨i, rfl⟩ := D.exhaustive P
    exact ⟨i + 3, by simp [stream]⟩
  obtain ⟨C, hC, hm, hl, hr⟩ := codes_exist_for stream hs lower
  refine ⟨C, fun i hi => ?_, hm, hl, ?_⟩
  · rw [hC]; exact ite_eq_left hi
  · rw [hC]; exact hr

theorem prefix_exists : ∃ C : Code, Prefix C := by
  obtain ⟨C, hC, _⟩ := prefix_exists_for (fun _ => 0)
  exact ⟨C, hC⟩

variable {C : Code} (hC : Prefix C)
include hC

private lemma mode_eq (i : ℕ) (hi : i < 3) (σ : Gal(ℂ/K)) :
    C.modeAt good_x i σ = block.phase X₀ σ.toRingEquiv ^ (i : ZMod 3).val := by
  rw [Code.modeAt, hC i hi, Packet.character, modeHom_apply]
  change mode X₀ ((0, fun j => ⟨block, if j = 0 then (i : ZMod block.m) else 0⟩) : Word 5)
    σ.toRingEquiv = block.phase X₀ σ.toRingEquiv ^ (i : ZMod block.m).val
  simp only [mode, Fin.val_zero, pow_zero, one_mul]
  rw [prod_eq_single_of_mem 0 (mem_univ _) (fun j _ hj => by simp [hj]), ite_eq_left rfl]

/-- Every character already appears at its cubic exponent, so no later
packet is needed. The degree forces all three early positions to be active. -/
theorem support_eq : C.support good_x L = {0, 1, 2} := by
  apply eq_of_subset_of_card_le
  · intro i hi
    obtain ⟨χ, rfl⟩ := (C.mem_support good_x L i).mp hi
    obtain ⟨a, ha⟩ := Five.character_eq_phase_pow finrank_L χ
    have hr : C.Reads good_x L χ a.val := by
      intro σ
      rw [mode_eq hC _ a.val_lt, ZMod.natCast_zmod_val, ha]
    have he : C.index good_x L χ ≤ a.val := Nat.find_min' _ hr
    have hlt : C.index good_x L χ < 3 := he.trans_lt a.val_lt
    simp only [mem_insert, mem_singleton]
    omega
  · rw [C.support_card, finrank_L]
    decide

/-- The actual labels, not just their orders, with the orientation of `shiftIndex`. -/
theorem phases_eq (σ : Gal(ℂ/K)) {j : ZMod 3} (hj : Five.shiftIndex σ = j)
    (i : ℕ) (hi : i < 3) :
    (C.phases good_x L (σ.restrictNormal L) i).val.val = principal 3 ^ ((i : ZMod 3) * j).val := by
  have hm : i ∈ C.support good_x L := by
    rw [support_eq hC]
    simp only [mem_insert, mem_singleton]
    omega
  change C.frequency good_x L i (σ.restrictNormal L) = _
  rw [← C.freq_reads good_x L i hm σ, mode_eq hC i hi, Five.X₀,
    block.phase_eq_frobIndex x Five.norm_X₀_lt_one]
  change (principal 3 ^ (Five.shiftIndex σ).val) ^ (i : ZMod 3).val = _
  rw [hj, ← pow_mul]
  apply pow_eq_pow_of_modEq _ (principal_primitive 3).pow_eq_one
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, ZMod.natCast_zmod_val,
    ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, mul_comm]

end TorsionFields.RayWave.Cubic
