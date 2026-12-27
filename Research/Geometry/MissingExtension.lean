import Research.Geometry.MissingBase
import Mathlib.Algebra.Module.ZMod

noncomputable section
namespace TorsionFields.Geometry.Missing

variable {G : Type} [CommGroup G] {t n : ℕ} [Fact t.Prime]

private lemma split_subgroup (H : Subgroup G) [Module (ZMod t) (Additive G)]
    [Module (ZMod t) (Additive H)] : ∃ r : G →* H, ∀ x : H, r x.val = x := by
  have hi : Function.Injective ((MonoidHom.toAdditive H.subtype).toZModLinearMap t) := by
    intro x y h
    exact Additive.toMul.injective (H.subtype_injective (congrArg Additive.toMul h))
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.mpr hi)
  refine ⟨MonoidHom.toAdditive.symm r.toAddMonoidHom, fun x => ?_⟩
  exact congrArg Additive.toMul (DFunLike.congr_fun hr (Additive.ofMul x))

/-- Every subgroup of an elementary abelian group is a retract: split the
inclusion as a linear map over the prime field. -/
private lemma exists_retraction (ht : ∀ x : G, x ^ t = 1) (H : Subgroup G) :
    ∃ r : G →* H, ∀ x : H, r x.val = x := by
  let mG : Module (ZMod t) (Additive G) := AddCommGroup.zmodModule fun x =>
    Additive.toMul.injective ((toMul_nsmul t x).trans (ht x.toMul))
  let mH : Module (ZMod t) (Additive H) := AddCommGroup.zmodModule fun x => by
    apply Additive.toMul.injective
    rw [toMul_nsmul]
    exact Subtype.ext (by rw [Subgroup.coe_pow]; exact ht _)
  exact split_subgroup (t := t) H

/-- A character on `U` extends to `G` killing `P` if it kills the relations
on `U` forced by `P` and the exponent of the target. -/
theorem extend_character (U P : Subgroup G) (χ : U →* V t n)
    (h : (relations G P t).subgroupOf U ≤ χ.ker) :
    ∃ f : G →* V t n, P ≤ f.ker ∧ ∀ x : U, f x.val = χ x := by
  let R := relations G P t
  let q := QuotientGroup.mk' R
  have ht (x : G ⧸ R) : x ^ t = 1 := by
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective R x
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (show y ^ t ∈ R from
      (show (powMonoidHom (α := G) t).range ≤ R from le_sup_right) ⟨y, rfl⟩)
  let u := q.comp U.subtype
  have hu : u.rangeRestrict.ker ≤ χ.ker := by
    rw [MonoidHom.ker_rangeRestrict]
    intro x hx
    exact h (Subgroup.mem_subgroupOf.mpr ((QuotientGroup.eq_one_iff x.val).mp hx))
  obtain ⟨s, hs⟩ := u.rangeRestrict_surjective.hasRightInverse
  let ψ := u.rangeRestrict.liftOfRightInverse s hs ⟨χ, hu⟩
  obtain ⟨r, hr⟩ := exists_retraction ht u.range
  refine ⟨(ψ.comp r).comp q, ?_, ?_⟩
  · intro x hx
    have hq : q x = 1 := (QuotientGroup.eq_one_iff x).mpr ((show P ≤ R from le_sup_left) hx)
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, hq, map_one]
  · intro x
    change ψ (r (u.rangeRestrict x).val) = χ x
    rw [hr]
    exact MonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨χ, hu⟩ x

#print axioms extend_character
end TorsionFields.Geometry.Missing
