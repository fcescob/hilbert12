import Research.Geometry.LocalProducts
import Research.Geometry.LocalPowersAdic

noncomputable section
namespace TorsionFields.Geometry
open TorsionFields.Rigidity.CM
open scoped Classical

variable {K : Type} [Field K] [NumberField K] (S : Set (Row K)) (v : Place ℚ) {m : ℕ}

/-- The powers are taken inside the full local kernel, not inside the ambient
unit group. The only coordinates needed are the finitely many places over `v`. -/
theorem blockKernel_pow_finiteIndex (hm : 0 < m) :
    (powMonoidHom (α := blockKernel S v) m).range.FiniteIndex :=
  LocalPowers.finiteIndex_pow_of_adicEmbedding (fun w : DiagonalKernel.Above K v => w.val)
    (blockComponents S v) (continuous_blockComponents S v) (injective_blockComponents S v) hm

/-- The same finite-index statement in the idèle group. -/
theorem blockKernel_map_pow_isFiniteRelIndex (hm : 0 < m) :
    ((blockKernel S v).map (powMonoidHom m)).IsFiniteRelIndex (blockKernel S v) := by
  have := blockKernel_pow_finiteIndex S v hm
  rw [Subgroup.isFiniteRelIndex_iff_finiteIndex]
  apply Subgroup.finiteIndex_of_le (H := (powMonoidHom (α := blockKernel S v) m).range)
  rintro _ ⟨x, rfl⟩
  exact ⟨x.val, x.property, rfl⟩

variable {D : Type*} [Group D]

/-- A bounded-exponent abstract image of a block is finite. -/
theorem blockKernel_finite_range_of_pow_eq_one (f : blockKernel S v →* D) (hm : 0 < m)
    (hf : ∀ x, f x ^ m = 1) : Finite f.range :=
  LocalPowers.finite_range_of_pow_eq_one f (blockKernel_pow_finiteIndex S v hm) hf

/-- Restriction of an arbitrary idèle homomorphism to a block. -/
theorem blockKernel_finite_map_of_pow_eq_one (f : IdeleGroup K →* D) (hm : 0 < m)
    (hf : ∀ x ∈ blockKernel S v, f x ^ m = 1) : Finite ((blockKernel S v).map f) := by
  have h := blockKernel_finite_range_of_pow_eq_one S v (f.comp (blockKernel S v).subtype) hm
    (fun x => hf x.val x.property)
  rwa [MonoidHom.range_comp, Subgroup.range_subtype] at h

#print axioms blockKernel_pow_finiteIndex
#print axioms blockKernel_map_pow_isFiniteRelIndex
#print axioms blockKernel_finite_range_of_pow_eq_one
#print axioms blockKernel_finite_map_of_pow_eq_one
end TorsionFields.Geometry
