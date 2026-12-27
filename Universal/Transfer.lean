import Universal.Slots
import Universal.Generation
import Universal.Artin
import DivisionFrobenius.TransferProof

/-! Sections 3–4. Import the proved primary transfers (including the doubled
2-primary order) and Nyll reciprocity. Only the frequency-one realization of a
character is used, not the signed-ray paper's special-value theorem. -/

noncomputable section
namespace TorsionFields
open Hilbert12 DivisionFrobenius DivisionFrobenius.Assembly
open DivisionFrobenius.Families DivisionFrobenius.Characters
open scoped Classical IsMulCommutative

namespace Transfer
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    {L : IntermediateField K ℂ} [FiniteDimensional K L] [IsAbelianGalois K L]

attribute [local instance] DivisionFrobenius.Assembly.algRay

omit [FiniteDimensional K L] in
/-- The arithmetic class used by the transfer construction really does act by
restriction to the prescribed embedded subfield. -/
lemma restrict_ray (C : ClassFieldTheory K) (m : Modulus K) (hL : L ≤ C.rayField m)
    (σ : Gal(ℂ/K)) :
    restrictContained hL (resL C m (σ.restrictNormal (Kb K))) = σ.restrictNormal L := by
  refine AlgEquiv.ext fun a => Subtype.ext ?_
  rw [restrictContained_apply_coe]
  let b := IntermediateField.inclusion hL a
  have he := AlgEquiv.restrictNormal_commutes (σ.restrictNormal (Kb K)) (C.rayField m) b
  exact (congrArg (fun z : Kb K => (z : ℂ)) he).trans
    ((restrict_coe σ (algebraMap (C.rayField m) (Kb K) b)).trans
      (AlgEquiv.restrictNormal_commutes σ L a).symm)

/-- Every character of an actual finite abelian subextension is a bounded
signed word in the exact arithmetic realization inside the relative algebraic closure. -/
theorem word_exists (χ : Gal(L/K) →* ℂ) :
    ∃ (n : ℕ) (a : Inputs.Input K (n+1)), ∀ σ : Gal(ℂ/K),
      χ (σ.restrictNormal L) = (((family n).lamPow a 1 (σ.restrictNormal (Kb K)) : Kb K) : ℂ) := by
  let C := cft K
  obtain ⟨m, hm⟩ := C.cofinal L ⟨inferInstance,inferInstance,fun _ _ => mul_comm' _ _⟩
  let ρ := (χ.comp (restrictContained hm)).comp (C.artinEquiv m).toMonoidHom
  let ψ : AddChar (Additive (RayClass m)) ℂ := AddChar.toMonoidHomEquiv.symm ρ
  let : Fintype (RayClass m) := C.rayClassFintype m
  have hmpos : 0 < m.finite.absNorm := Nat.pos_of_ne_zero (fun he =>
    m.finite_ne_bot (Ideal.absNorm_eq_zero_iff.mp he))
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.mul_pos (Fintype.card_pos (α := RayClass m)) hmpos).ne'
  rw [Nat.succ_eq_add_one] at hn
  have he (g : Additive (RayClass m)) : ψ g ^ (n + 1) = 1 := by
    change ρ g.toMul ^ (n+1) = 1
    rw [← hn,pow_mul,← map_pow,pow_card_eq_one,map_one,one_pow]
  have hnorm : condNorm C m (kerSub (Γ := RayClass m) ψ) ≤ n+1 := by
    rw [← hn]
    exact (condNorm_le C m _).trans (Nat.le_mul_of_pos_left _ Fintype.card_pos)
  obtain ⟨a, ha⟩ := realizationAt_one C m (Rounding.rounding K)
    (transferKummer_of_bounded C m (transferBounded_of C m roundingVec
      (TransferProof.transferSigned C m))) ψ n he hnorm
  refine ⟨n,a,fun σ => ?_⟩
  rw [ha]
  change χ (σ.restrictNormal L) = χ (restrictContained hm
    (C.artinEquiv m ((C.artinEquiv m).symm (resL C m (σ.restrictNormal (Kb K))))))
  rw [MulEquiv.apply_symm_apply,restrict_ray]

theorem supplies {x : K} (hL : Compatible x L) (χ : Gal(L/K) →* ℂ) :
    Supplied x (fun σ => χ (σ.restrictNormal L)) := by
  obtain ⟨n,a,ha⟩ := word_exists χ
  refine supplied a ha ?_
  intro v w hv hw σ τ hσ hτ
  apply congrArg χ
  refine AlgEquiv.ext fun z => Subtype.ext ?_
  exact (AlgEquiv.restrictNormal_commutes σ L z).trans
    ((hL v w hv hw σ τ hσ hτ z z.property).trans (AlgEquiv.restrictNormal_commutes τ L z).symm)

end Transfer
end TorsionFields
