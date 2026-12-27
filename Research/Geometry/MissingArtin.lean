import Research.Geometry.IdelicIndex

noncomputable section
namespace TorsionFields.Geometry.Missing
open IntermediateField

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
variable {G : Type} [CommGroup G] [Finite G]

/-- The extension cut out by an open finite quotient trivial on principal idèles
and at infinity. Its Galois group realizes the specified quotient with arithmetic
reciprocity, not merely up to an unspecified automorphism of the target. -/
theorem exists_artin_quotient (χ : IdeleGroup K →* G) (hs : Function.Surjective χ)
    (hp : IdeleGroup.principalSubgroup K ≤ χ.ker) (ho : IsOpen (χ.ker : Set (IdeleGroup K)))
    (hi : ∀ u : IdeleGroup K, u.2 = 1 → χ u = 1) :
    ∃ (E : IntermediateField K ℂ) (hE : E ≤ KAb K) (_ : FiniteDimensional K E)
      (e : Gal((restrict hE)/K) ≃* G), ∀ u, e (recKOn hE u) = χ u := by
  let F := fixedField (χ.ker.map (recK K))
  let E := lift (F := KAb K) F
  have hE : E ≤ KAb K := lift_le F
  have hk : (recKOn hE).ker = χ.ker := by
    ext u
    rw [MonoidHom.mem_ker, recKOn_eq_one_iff]
    simp only [Fixes, E, mem_lift, ← IntermediateField.mem_fixingSubgroup_iff]
    exact recK_mem_fixingSubgroup_iff χ.ker hp hi (χ.ker.isClosed_of_isOpen ho) u
  have hr : Function.Surjective (recKOn hE) :=
    (AlgEquiv.restrictNormalHom_surjective (KAb K)).comp recK_surjective
  let r := QuotientGroup.quotientKerEquivOfSurjective (recKOn hE) hr
  let q := (QuotientGroup.quotientMulEquivOfEq hk).trans
    (QuotientGroup.quotientKerEquivOfSurjective χ hs)
  let e := r.symm.trans q
  have : Finite Gal((restrict hE)/K) := Finite.of_equiv G e.symm.toEquiv
  have : FiniteDimensional K (restrict hE) := IsGalois.finiteDimensional_of_finite K _
  let a := (liftAlgEquiv (restrict hE)).trans (equivOfEq (lift_restrict hE))
  refine ⟨E, hE, Module.Finite.of_surjective a.toLinearMap a.surjective, e, fun u => ?_⟩
  change q (r.symm (r (QuotientGroup.mk u))) = χ u
  rw [r.symm_apply_apply]
  rfl

#print axioms exists_artin_quotient
end TorsionFields.Geometry.Missing
