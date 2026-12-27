import Research.Geometry.CMComparisonPair
import Research.Geometry.CMConjugateType

/-! Return comparisons are actual order scalars. Schematic density is used
only on the total space, where the base is the ring of integers. -/
noncomputable section
namespace TorsionFields.Geometry.CMModel
open AlgebraicGeometry CategoryTheory NumberField New
open scoped Classical
set_option maxHeartbeats 900000

variable {E L : Type} [Field E] [CMType E] [Field L] [NumberField L] {η : L →+* ℂ}
  (G : GoodModel E L η)

namespace GoodModel

/-- The order on the whole model. -/
def mulMap (a : 𝓞 E) : G.A.left ⟶ G.A.left := (a • 𝟙 G.A).left

lemma mulMap_over (a : 𝓞 E) : G.mulMap a ≫ G.A.hom = G.A.hom := (a • 𝟙 G.A).w

lemma mulMap_linear (a : 𝓞 E) : RelativeLinear (𝓞 E) G.A G.A (𝟙 _) (G.mulMap a) := by
  have : IsLinear (R := 𝓞 E) (a • 𝟙 G.A) :=
    ⟨fun b => by rw [ModuleObj.comp_smul,Category.comp_id,smul_comm]⟩
  exact RelativeLinear.of_linear _ _

@[simp] lemma mulMap_one : G.mulMap 1 = 𝟙 _ := by rw [mulMap,one_smul]; rfl

lemma mulMap_natCast (m : ℕ) : G.mulMap (m : 𝓞 E) = (m • 𝟙 G.A).left := by
  rw [mulMap,Nat.cast_smul_eq_nsmul]

lemma mulMap_mul (a b : 𝓞 E) : G.mulMap (a*b) = G.mulMap a ≫ G.mulMap b := by
  rw [mulMap,mulMap,mulMap,← Over.comp_left,ModuleObj.comp_smul,Category.comp_id,
    mul_comm a b,mul_smul]

lemma mulMap_commute {s : Base L ⟶ Base L} {f : G.A.left ⟶ G.A.left}
    (hf : RelativeLinear (𝓞 E) G.A G.A s f) (a : 𝓞 E) : G.mulMap a ≫ f = f ≫ G.mulMap a :=
  hf.smul_comp a

lemma mulMap_injective : Function.Injective G.mulMap := by
  intro a b hab
  apply orderScalar_injective_of_uniformisation G.u G.action
  apply Over.OverMorphism.ext
  apply G.cartesian.isPullback.hom_ext
  · rw [G.cartesian.smul_id_comp,G.cartesian.smul_id_comp]
    exact congrArg (G.q.left ≫ ·) hab
  · rw [Over.w,Over.w]

lemma mulMap_ne_zero_of_epi {a : 𝓞 E} (h : Epi (G.mulMap a)) : a ≠ 0 := by
  rintro rfl
  apply zero_ne_one (α := 𝓞 E)
  apply G.mulMap_injective
  rw [← cancel_epi (G.mulMap 0),← G.mulMap_mul,← G.mulMap_mul,zero_mul,zero_mul]

lemma mulMap_epi {a : 𝓞 E} (ha : a ≠ 0) : Epi (G.mulMap a) := by
  have := Variety.isIsogeny_globalOrderScalar G.A a ha
  exact Flat.epi_of_flat_of_surjective (a • 𝟙 G.A).left

lemma q_dominant : IsSchemeTheoreticallyDominant G.q.left := by
  have : IsSchemeTheoreticallyDominant (complexPoint η) :=
    ModelDescent.isSchemeTheoreticallyDominant_specMap _
      (η.injective.comp (IsFractionRing.injective (𝓞 L) L))
  exact .of_isPullback G.cartesian.isPullback.flip

theorem exists_unique_scalar {f : G.A.left ⟶ G.A.left}
    (hf : RelativeLinear (𝓞 E) G.A G.A (𝟙 _) f) : ∃! a : 𝓞 E, f = G.mulMap a := by
  obtain ⟨t,⟨ht,he⟩,_⟩ := hf.lift G.cartesian G.cartesian (Category.comp_id _)
  obtain ⟨a,rfl⟩ := exists_scalar_of_ideal_periods G.u G.action G.I G.lattice t
  have := G.q_dominant
  have H : f = G.mulMap a := by
    apply ModelDescent.hom_ext_of_dominant G.A.hom _ G.q.left
    · exact he.symm.trans (G.cartesian.smul_id_comp a)
    · rw [hf.over,Category.comp_id,G.mulMap_over]
  exact ⟨a,H,fun b hb => G.mulMap_injective (hb.symm.trans H)⟩

end GoodModel

variable {K : Type} [Field K] [Algebra K L] {G} (C : Comparisons K G)

namespace Comparisons

/-- Powers of the comparison have the expected base map, with no cocycle
assumption and no choice of identification between successive pullbacks. -/
lemma back_pow (σ : Gal(L/K)) (n : ℕ) :
    RelativeLinear (𝓞 E) G.A G.A (baseAut (σ^n)⁻¹) (End.of (C.back σ) ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero,inv_one,baseAut_one,End.one_def,← G.mulMap_one]
    exact G.mulMap_linear 1
  | succ n ih =>
    rw [pow_succ',pow_succ',mul_inv_rev,baseAut_mul,End.mul_def]
    exact ih.comp (C.back_linear σ)

lemma back_pow_epi (σ : Gal(L/K)) (n : ℕ) : Epi (End.of (C.back σ) ^ n) := by
  induction n with
  | zero => rw [pow_zero,End.one_def]; infer_instance
  | succ n ih =>
    have := C.back_epi σ
    rw [pow_succ,End.mul_def]
    exact epi_comp _ _

theorem exists_back_power_scalar (σ : Gal(L/K)) {n : ℕ} (h : σ^n = 1) :
    ∃ b : 𝓞 E, b ≠ 0 ∧ End.of (C.back σ) ^ n = G.mulMap b := by
  have H := C.back_pow σ n
  rw [h,inv_one,baseAut_one] at H
  obtain ⟨b,hb,_⟩ := G.exists_unique_scalar H
  exact ⟨b,G.mulMap_ne_zero_of_epi (hb ▸ C.back_pow_epi σ n),hb⟩

lemma back_mul_forth (σ τ : Gal(L/K)) :
    RelativeLinear (𝓞 E) G.A G.A (𝟙 _) (C.back τ ≫ C.back σ ≫ C.forth (σ*τ)) := by
  have h := (C.back_linear τ).comp ((C.back_linear σ).comp (C.forth_linear (σ*τ)))
  rw [← baseAut_mul,← baseAut_mul,← mul_assoc,← mul_inv_rev,inv_mul_cancel,baseAut_one] at h
  exact h

/-- The denominator of the multiplicative defect depends only on the
product in the *finite* group, not on any larger field of torsion points. -/
theorem exists_defect_num (σ τ : Gal(L/K)) :
    ∃ d : 𝓞 E, d ≠ 0 ∧ G.mulMap d ≫ C.back (σ*τ) =
      C.back τ ≫ C.back σ ≫ G.mulMap (C.m (σ*τ)) := by
  obtain ⟨d,hd,_⟩ := G.exists_unique_scalar (C.back_mul_forth σ τ)
  have := C.back_epi τ
  have := C.back_epi σ
  have := C.forth_epi (σ*τ)
  exact ⟨d,G.mulMap_ne_zero_of_epi (by rw [← hd]; infer_instance),by
    rw [← hd,Category.assoc,Category.assoc,C.forth_back,G.mulMap_natCast]⟩

end Comparisons
#print axioms GoodModel.exists_unique_scalar
#print axioms Comparisons.exists_defect_num
#print axioms Comparisons.exists_back_power_scalar
end TorsionFields.Geometry.CMModel
