import Research.Geometry.CMReflex
import Research.Geometry.UniversalRows

/-! The finite Galois action on the embeddings and rows of the base field. -/

noncomputable section
namespace TorsionFields.Geometry.KernelResidue

open IntermediateField
open scoped Pointwise

abbrev D (K : Type) [Field K] [NumberField K] := normalClosure ℚ K ℂ

scoped instance numberFieldD {K : Type} [Field K] [NumberField K] : NumberField (D K) :=
  NumberField.of_module_finite ℚ _

scoped instance galoisD {K : Type} [Field K] [NumberField K] : IsGalois ℚ (D K) := by
  have : Normal ℚ (D K) := CMReflex.normal
  exact IsGalois.mk

variable (K : Type) [Field K] [NumberField K]

abbrev j : Emb K ≃ (K →ₐ[ℚ] D K) := (normalClosure.algHomEquiv ℚ K ℂ).symm

theorem j_apply (i : Emb K) (x : K) : (j K i x : ℂ) = i x := rfl

def act (σ : Gal(D K/ℚ)) (i : Emb K) : Emb K := (j K).symm (σ.toAlgHom.comp (j K i))

theorem j_act (σ : Gal(D K/ℚ)) (i : Emb K) :
    j K (act K σ i) = σ.toAlgHom.comp (j K i) := (j K).apply_symm_apply _

theorem j_act_apply (σ : Gal(D K/ℚ)) (i : Emb K) (x : K) :
    j K (act K σ i) x = σ (j K i x) := DFunLike.congr_fun (j_act K σ i) x

@[simp] theorem act_one (i : Emb K) : act K 1 i = i := (j K).symm_apply_apply i

theorem act_mul (σ τ : Gal(D K/ℚ)) (i : Emb K) :
    act K (σ * τ) i = act K σ (act K τ i) := by
  apply (j K).injective
  rw [j_act, j_act, j_act]
  rfl

/-- The inverse permutation is the action of the inverse automorphism. -/
def actEquiv (σ : Gal(D K/ℚ)) : Equiv.Perm (Emb K) where
  toFun := act K σ
  invFun := act K σ⁻¹
  left_inv i := by rw [← act_mul, inv_mul_cancel, act_one]
  right_inv i := by rw [← act_mul, mul_inv_cancel, act_one]

@[simp] theorem actEquiv_apply (σ : Gal(D K/ℚ)) (i : Emb K) : actEquiv K σ i = act K σ i := rfl

@[simp] theorem actEquiv_symm_apply (σ : Gal(D K/ℚ)) (i : Emb K) :
    (actEquiv K σ).symm i = act K σ⁻¹ i := rfl

theorem act_allRows (σ : Gal(D K/ℚ)) {B : Row K} (hB : B ∈ allRows K) :
    act K σ '' B ∈ allRows K := by
  obtain ⟨g, hg⟩ := exists_complex_lift σ
  have he : act K σ = fun i => g • i := funext fun i => AlgHom.ext fun x => (hg (j K i x)).symm
  rw [he, Set.image_smul]
  exact smul_mem_allRows hB g

theorem act_preimage_allRows (σ : Gal(D K/ℚ)) {B : Row K} (hB : B ∈ allRows K) :
    act K σ ⁻¹' B ∈ allRows K := by
  rw [show act K σ ⁻¹' B = act K σ⁻¹ '' B from
    ((actEquiv K σ).symm.image_eq_preimage_symm B).symm]
  exact act_allRows K _ hB

#print axioms j_act_apply
#print axioms act_one
#print axioms act_mul
#print axioms act_allRows
#print axioms act_preimage_allRows

end TorsionFields.Geometry.KernelResidue
