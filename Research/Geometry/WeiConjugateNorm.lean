import Research.Geometry.WeiBase

noncomputable section
namespace TorsionFields.Geometry.Wei
open NumberField

/-- The norm after transfer from the real subfield is squaring, on idèles themselves. -/
theorem norm_extension {K : Type} [Field K] [NumberField K] [IsCMField K]
    (s : IdeleGroup (Plus K)) :
    IdeleGroup.norm (Plus K) K (IdeleGroup.extension (Plus K) K s) = s ^ 2 := by
  rw [IdeleGroup.extension, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    IdeleGroup.norm_relativeIdeleBaseChangeMulEquiv, RelativeIdeleGroup.norm_inclusion,
    Algebra.IsQuadraticExtension.finrank_eq_two]

#print axioms norm_extension
end TorsionFields.Geometry.Wei
