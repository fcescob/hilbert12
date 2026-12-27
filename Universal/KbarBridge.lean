import Universal.ShortTransfer
import Universal.Artin
import DivisionFrobenius.CFTTransfer

noncomputable section
namespace TorsionFields.Budget

open Hilbert12 DivisionFrobenius DivisionFrobenius.Families DivisionFrobenius.Assembly
open scoped TorsionFields.Ray

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]

attribute [local instance] CFT.algRayF in
/-- Lifting an automorphism fixing `F` preserves its restriction to the ray field. -/
private lemma exists_ray_lift (F : IntermediateField K (Kb K)) [FiniteDimensional K F]
    (f : Modulus F) (ψ : RayClass f →* ℂˣ) (h : F.fixingSubgroup) :
    ∃ σ : Gal(ℂ/F), (∀ x : Kb K, σ x = (h.val x : ℂ)) ∧
      CFT.galCharFix F (cft F) f ψ h = ψ (Ray.classOf f σ) := by
  obtain ⟨s, hs⟩ := exists_algebraicClosure_lift h.val
  let σ : Gal(ℂ/F) := { s.toRingEquiv with
    commutes' := fun x => (hs x).trans (congrArg Subtype.val (h.property x)) }
  refine ⟨σ, hs, ?_⟩
  let : IsScalarTower ((cft F).rayField f) (Kb K) ℂ :=
    .of_algebraMap_eq fun x => (CFT.coe_rayEmb F (cft F) f x).symm
  rw [CFT.galCharFix_apply, CFT.galChar_apply]
  exact congrArg (fun g => ψ (((cft F).artinEquiv f).symm g))
    (CFT.restrictNormal_eq_of_commute σ (F.fixingSubgroupEquiv h) hs).symm

variable {n r T : ℕ} (d : DigitArray.Div (len n))
  (f : Modulus (En (K := K) n d)) (ψ : RayClass f →* ℂˣ)

/-- A small integral complex eigenvector gives a bounded eigenvector in `K̄` for `H_d`. -/
theorem kbarEigen_of_smallEigen
    (h : SmallEigen (En (K := K) n d) r T (fun σ => (ψ (Ray.classOf f σ) : ℂ))) :
    KbarEigen d r T (CFT.galCharH n d (cft (En (K := K) n d)) f ψ) := by
  obtain ⟨z, hz, hi, hb, he⟩ := h
  let y : Kb K := ⟨z, mem_Kb hi.tower_top⟩
  refine ⟨y, fun hy => hz (congrArg Subtype.val hy),
    (isIntegral_algebraMap_iff (B := ℂ)).mp hi, ?_, ?_⟩
  · intro τ
    have : Algebra.IsAlgebraic ℚ (Kb K) := Algebra.IsAlgebraic.trans ℚ K (Kb K)
    obtain ⟨s, hs⟩ := exists_complex_aut_between (algebraMap (Kb K) ℂ).toRatAlgHom τ.toRatAlgHom
    have hτ : s z = τ y := hs y
    rw [← hτ]
    exact hb s.toRingEquiv
  · intro g
    let h' := Subgroup.inclusion (CFT.H_eq_fixingSubgroup (K := K) n d).le g
    obtain ⟨σ, hσ, hψ⟩ := exists_ray_lift (En (K := K) n d) f ψ h'
    exact (hσ y).symm.trans ((he σ).trans (congrArg (fun a : ℂˣ => (a : ℂ) * z) hψ.symm))

/-- Restriction to the ray field preserves the exponent bound on the character. -/
lemma galCharH_pow (hψ : ∀ g, ψ g ^ d.val = 1) :
    ∀ h, CFT.galCharH n d (cft (En (K := K) n d)) f ψ h ^ d.val = 1 := by
  intro h
  rw [CFT.galCharH_apply, CFT.galCharFix_apply, CFT.galChar_apply]
  exact hψ _

end TorsionFields.Budget
