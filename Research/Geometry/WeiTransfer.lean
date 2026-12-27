import Research.Geometry.WeiTransferDescent
import Research.Geometry.WeiNormTower
import Research.Geometry.WeiConjugateNorm

noncomputable section
namespace TorsionFields.Geometry.Wei
open NumberField

/-- On the transfer image, restriction to the maximal abelian extension of the
real subfield is squaring before transfer. Thus the joint kernel has exponent two. -/
theorem joint_kernel_sq (K : Type) [Field K] [NumberField K] [Algebra K ℂ] [IsCMField K]
    (hfield : ∀ t, Fixes (recK K t) (field K) ↔ recK K t ∈ subgroup K)
    (t : IdeleGroup K) (hf : Fixes (recK K t) (field K))
    (hr : Fixes (recK K t) (realAbelian K)) : recK K t ^ 2 = 1 := by
  obtain ⟨s, _, he⟩ := Subgroup.mem_map.mp ((hfield t).mp hf)
  rw [← he] at hr ⊢
  have hs := (fixes_realAbelian_iff (IdeleGroup.extension (Plus K) K s)).mp hr
  rw [norm_extension, map_pow] at hs
  obtain ⟨V, hV⟩ := exists_transfer K
  rw [← hV, ← map_pow, hs, map_one]

#print axioms joint_kernel_sq

end TorsionFields.Geometry.Wei
