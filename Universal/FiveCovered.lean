import Universal.FiveGenerator
import Universal.FivePeriod

noncomputable section
namespace TorsionFields.Five
open IntermediateField Multiplicative

abbrev shiftIndex (σ : Gal(ℂ/K)) : ZMod 3 := block.frobIndex x norm_X₀_lt_one σ

theorem frobIndex_mul (σ τ : Gal(ℂ/K)) :
    shiftIndex (σ * τ) = shiftIndex σ + shiftIndex τ := by
  let z := AddChar.zmodChar 3 (principal_primitive 3).pow_eq_one
  have hz : Function.Injective z := fun a b h =>
    ZMod.val_injective _ ((principal_primitive _).pow_inj a.val_lt b.val_lt h)
  have he (ρ : Gal(ℂ/K)) : z (shiftIndex ρ) = block.phaseHom x norm_X₀_lt_one ρ :=
    (block.phase_eq_frobIndex x norm_X₀_lt_one ρ).symm
  apply hz
  rw [z.map_add_eq_mul, he, he, he, map_mul]

variable [IsAbelianGalois K L]

private lemma restrict_eq_of_index_eq (σ τ : Gal(ℂ/K)) (h : shiftIndex σ = shiftIndex τ) :
    AlgEquiv.restrictNormalHom L σ = AlgEquiv.restrictNormalHom L τ := by
  have hw : σ w = τ w := (map_w norm_X₀_lt_one σ).trans
    ((congrArg rootAt h).trans (map_w norm_X₀_lt_one τ).symm)
  have he : σ.toAlgHom.comp L.val = τ.toAlgHom.comp L.val :=
    adjoin_algHom_ext K (by rintro _ rfl; exact hw)
  apply AlgEquiv.ext
  intro a
  apply Subtype.ext
  rw [AlgEquiv.restrictNormalHom_apply, AlgEquiv.restrictNormalHom_apply]
  exact DFunLike.congr_fun he a

private def indexOf (g : Gal(L/K)) : ZMod 3 :=
  shiftIndex (complex_restrict_surjective L g).choose

variable [FiniteDimensional K L] (hdeg : Module.finrank K L = 3)
include hdeg

/-- The labels of any system of lifts are distinct since the image of `w` determines
an automorphism. The cubic degree then exhausts the three labels. -/
private lemma indexOf_bijective : Function.Bijective indexOf := by
  apply (Nat.bijective_iff_injective_and_card _).mpr
  refine ⟨fun g g' h => ?_, ?_⟩
  · exact (complex_restrict_surjective L g).choose_spec.symm.trans
      ((restrict_eq_of_index_eq (complex_restrict_surjective L g).choose
        (complex_restrict_surjective L g').choose h).trans
          (complex_restrict_surjective L g').choose_spec)
  · rw [IsGalois.card_aut_eq_finrank, hdeg, Nat.card_eq_fintype_card, ZMod.card]

private lemma indexOf_restrict (σ : Gal(ℂ/K)) :
    indexOf (AlgEquiv.restrictNormalHom L σ) = shiftIndex σ := by
  obtain ⟨g, hg⟩ := (indexOf_bijective hdeg).surjective (shiftIndex σ)
  have he := restrict_eq_of_index_eq (complex_restrict_surjective L g).choose σ hg
  rw [(complex_restrict_surjective L g).choose_spec] at he
  rwa [← he]

/-- The additive labelling of the cubic group with orientation fixed by the analytic phase. -/
def label : Gal(L/K) ≃* Multiplicative (ZMod 3) where
  toEquiv := (Equiv.ofBijective indexOf (indexOf_bijective hdeg)).trans ofAdd
  map_mul' g g' := by
    obtain ⟨σ, rfl⟩ := complex_restrict_surjective L g
    obtain ⟨τ, rfl⟩ := complex_restrict_surjective L g'
    rw [← map_mul]
    exact congrArg ofAdd ((indexOf_restrict hdeg (σ * τ)).trans
      ((frobIndex_mul σ τ).trans (congrArg₂ (· + ·) (indexOf_restrict hdeg σ).symm
        (indexOf_restrict hdeg τ).symm)))

theorem label_restrict (σ : Gal(ℂ/K)) :
    label hdeg (σ.restrictNormal L) = ofAdd (shiftIndex σ) :=
  congrArg ofAdd (indexOf_restrict hdeg σ)

theorem frobIndex_surjective : Function.Surjective shiftIndex := by
  intro j
  obtain ⟨g, hg⟩ := (label hdeg).surjective (ofAdd j)
  obtain ⟨σ, rfl⟩ := complex_restrict_surjective L g
  exact ⟨σ, ofAdd.injective ((label_restrict hdeg σ).symm.trans hg)⟩

theorem map_shifted (σ : Gal(ℂ/K)) (j : ZMod 3) :
    σ (shifted j) = shifted (j + shiftIndex σ) := by
  obtain ⟨τ, rfl⟩ := frobIndex_surjective hdeg j
  calc
    _ = (σ * τ) A := congrArg σ (map_A norm_X₀_lt_one τ).symm
    _ = shifted (shiftIndex (σ * τ)) := map_A norm_X₀_lt_one _
    _ = _ := by rw [frobIndex_mul, add_comm]

theorem shifted_mem_L (j : ZMod 3) : shifted j ∈ L := by
  have hr : rootAt j ∈ L := by
    obtain ⟨σ, rfl⟩ := frobIndex_surjective hdeg j
    let y : L := ⟨w, mem_adjoin_simple_self K w⟩
    rw [← map_w norm_X₀_lt_one]
    exact (AlgEquiv.restrictNormal_apply L σ y) ▸ (σ.restrictNormal L y).property
  have hu : (u : ℂ) ≠ 0 := (map_ne_zero (algebraMap K ℂ)).mpr u_ne_zero
  have he : shifted j = (rootAt j / (u : ℂ) + 1) / 3 := by
    rw [rootAt, mul_div_cancel_left₀ _ hu, sub_add_cancel, mul_div_cancel_left₀ _ (by norm_num)]
  rw [he]
  exact div_mem (add_mem (div_mem hr (L.algebraMap_mem u)) L.one_mem) (ofNat_mem L _)

theorem label_map_shifted (g : Gal(L/K)) (j : ZMod 3) :
    (g ⟨shifted j, shifted_mem_L hdeg j⟩ : ℂ) = shifted (j + (label hdeg g).toAdd) := by
  obtain ⟨σ, rfl⟩ := complex_restrict_surjective L g
  rw [AlgEquiv.restrictNormalHom_apply]
  change σ (shifted j) = shifted (j + (label hdeg (σ.restrictNormal L)).toAdd)
  rw [label_restrict]
  exact map_shifted hdeg σ j

theorem character_eq_phase_pow (χ : Gal(L/K) →* ℂ) :
    ∃ a : ZMod 3, ∀ σ : Gal(ℂ/K),
      χ (σ.restrictNormal L) = block.phase X₀ σ.toRingEquiv ^ a.val := by
  let g := (label hdeg).symm (ofAdd 1)
  have hg : label hdeg g = ofAdd 1 := (label hdeg).apply_symm_apply _
  have hp : χ g ^ 3 = 1 := by
    have h : g ^ 3 = 1 := by
      apply (label hdeg).injective
      rw [map_pow, hg, map_one (label hdeg)]
      decide
    rw [← map_pow, h, map_one]
  obtain ⟨n, hn, he⟩ := (principal_primitive 3).eq_pow_of_pow_eq_one hp
  refine ⟨n, fun σ => ?_⟩
  have hσ : σ.restrictNormal L = g ^ (shiftIndex σ).val := by
    apply (label hdeg).injective
    rw [label_restrict, map_pow, hg, ← ofAdd_nsmul, nsmul_eq_mul, mul_one,
      ZMod.natCast_zmod_val]
  rw [hσ, map_pow, ← he, ZMod.val_natCast, Nat.mod_eq_of_lt hn, X₀,
    block.phase_eq_frobIndex x norm_X₀_lt_one, pow_right_comm]
  rfl

theorem covered : Covered x L 5 := by
  intro χ
  obtain ⟨a, ha⟩ := character_eq_phase_pow hdeg χ
  refine ⟨(0, fun j => ⟨block, if j = 0 then a else 0⟩), fun σ => ?_⟩
  simp only [mode, Fin.val_zero, pow_zero, one_mul]
  rw [Finset.prod_eq_single_of_mem 0 (Finset.mem_univ _) (fun j _ hj => by simp [hj])]
  exact ha σ

end TorsionFields.Five
