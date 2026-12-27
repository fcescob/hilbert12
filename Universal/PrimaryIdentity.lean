import Universal.Artin
import Universal.ShortTransfer
import DivisionFrobenius.CFTTransfer
import DivisionFrobenius.RayDecomp

/-! Transfer for one primary factor, evaluated on complex automorphisms.
The common-modulus argument is adapted from `DivisionFrobenius.TransferProof.slot_primary`
in `signed_ray_class_fields`. It uses only the prime identity, not the size bound on the support. -/

noncomputable section
namespace TorsionFields.Budget
open NumberField Hilbert12 DivisionFrobenius DivisionFrobenius.Families
open DivisionFrobenius.Primary SignedRay.Effective
open scoped TorsionFields.Ray

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]

attribute [local instance] Assembly.algRay in
/-- Restricting through the algebraic closure gives the same Artin class as direct restriction. -/
lemma classChar_restrictNormal (f : Modulus K) {A : Type*} [CommGroup A]
    (χ : RayClass f →* A) (σ : Gal(ℂ/K)) :
    CFT.classChar (cft K) f χ (σ.restrictNormal (Kb K)) = χ (Ray.classOf f σ) := by
  rw [CFT.classChar_apply]
  apply congrArg χ
  apply ((cft K).artinEquiv f).injective
  rw [MulEquiv.apply_symm_apply, Ray.artin_classOf]
  refine AlgEquiv.ext fun a => Subtype.ext ?_
  rw [AlgEquiv.restrictNormal_apply]
  exact (congrArg (algebraMap (Kb K) ℂ)
    ((σ.restrictNormal (Kb K)).restrictNormal_commutes ((cft K).rayField f) a)).trans
    (σ.restrictNormal_commutes (Kb K) (algebraMap ((cft K).rayField f) (Kb K) a))

omit [Algebra K ℂ] in
private lemma rayClassMap_rayCls_of_mem {f g : Modulus K} (h : f.Divides g)
    {P : Ideal (𝓞 K)} (hP : P ∈ PrimeTo g) :
    rayClassMap h (CFT.rayCls g P) = CFT.rayCls f P := by
  rw [CFT.rayCls_of_mem g hP, rayClassMap_idealClass, CFT.rayCls_of_mem f (primeTo_le h hP)]
  rfl

/-- The primary character is the transfer from the cyclotomic field times its sign correction. -/
theorem primaryIdentity {n W : ℕ} {f : Modulus K} {χp : RayClass f →* ℂˣ} {p : ℕ}
    {hp : p ∈ (len n).primeFactors} (D : RayDecomp.PrimaryRay n W χp p hp) (hw : 0 < W)
    (hf : IdeleRay.FiniteSupport (places K W) f) (σ : Gal(ℂ/K)) :
    χp (Ray.classOf f σ) =
      (CFT.galCharH (K := K) n (ordProjDiv hp) (cft _) D.mL D.ψ).transfer
        (σ.restrictNormal (Kb K)) * D.ε (Ray.classOf D.mE σ) := by
  let g := f.lcmSigned D.mE
  have hfg : f.Divides g := Modulus.divides_lcmSigned_left _ _
  have hEg : D.mE.Divides g := Modulus.divides_lcmSigned_right _ _
  let χ : RayClass g →* ℂˣ := χp.comp (rayClassMap hfg) * (D.ε.comp (rayClassMap hEg))⁻¹
  let S := RayDecomp.primesOver K W ∪ (UniqueFactorizationMonoid.normalizedFactors g.finite).toFinset
  rw [← CFT.transfer_galChar_En (K := K) n (ordProjDiv hp) (cft _) D.mL D.ψ (cft K) g χ S
    ?_ (σ.restrictNormal (Kb K))]
  · rw [classChar_restrictNormal]
    simp only [χ, MonoidHom.mul_apply, MonoidHom.inv_apply, MonoidHom.comp_apply,
      Ray.classOf_map, inv_mul_cancel_right]
  · intro P hP hP0 hPS s hs
    have hPW : P ∉ RayDecomp.primesOver K W := fun h => hPS (Finset.mem_union_left _ h)
    have hPg : P ∈ PrimeTo g := CFT.mem_primeTo_of_not_mem g hP hP0
      fun h => hPS (Finset.mem_union_right _ h)
    simp only [χ, MonoidHom.mul_apply, MonoidHom.inv_apply, MonoidHom.comp_apply,
      rayClassMap_rayCls_of_mem hfg hPg, rayClassMap_rayCls_of_mem hEg hPg]
    rw [D.rayCls_eq hw.ne' hf P hP hP0 hPW s hs, mul_inv_cancel_right]

end TorsionFields.Budget
