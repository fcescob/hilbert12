import Research.Geometry.CMRealization
import Mathlib.NumberTheory.NumberField.House

/-! A marked division level of order at least three distinguishes the unit maps. -/
noncomputable section
namespace TorsionFields.Geometry.CMModel
open AlgebraicGeometry CategoryTheory NumberField New CMReflex
open scoped MonoidalCategory
set_option maxHeartbeats 1000000

/-- A nonzero algebraic integer has some conjugate of absolute value at least one,
whereas two roots of unity are at distance at most two at every embedding. -/
private lemma eq_one_of_congruent_root {E : Type} [Field E] [NumberField E]
    {n : ℕ} (hn : 3 ≤ n) {z : 𝓞 E} (hz : IsOfFinOrder z) (div : (n : 𝓞 E) ∣ z - 1) :
    z = 1 := by
  obtain ⟨t, ht⟩ := div
  by_cases h0 : t = 0
  · exact sub_eq_zero.mp (ht.trans (by rw [h0, mul_zero]))
  obtain ⟨σ, hσ⟩ := exists_conjugate_one_le_norm h0
  let e := σ.comp (algebraMap (𝓞 E) E)
  obtain ⟨m, hm, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hz
  have he : ‖e z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one
    (by rw [← map_pow, hpow, map_one]) hm.ne'
  have bound : (n : ℝ) ≤ 1 + 1 := calc
    (n : ℝ) ≤ n * ‖e t‖ := le_mul_of_one_le_right (Nat.cast_nonneg _) hσ
    _ = ‖e (z - 1)‖ := by rw [ht, map_mul, map_natCast, norm_mul, Complex.norm_natCast]
    _ ≤ 1 + 1 := by
      rw [map_sub, map_one]
      exact (norm_sub_le _ _).trans_eq (by rw [he, norm_one])
  have : n ≤ 1 + 1 := by exact_mod_cast bound
  omega

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {B : Row K} [CMType (field B)]
  {L : IntermediateField K ℂ} [NumberField L] [IsGalois K L]
  {G : GoodModel (field B) L L.val.toRingHom} {f g : G.A.left ⟶ G.A.left}

/-- Fixing even one point of the marked fibre forces the automorphism of the
base to be trivial. The resulting order-linear endomorphism is a scalar. -/
private lemma scalar_of_fixed_point (hf : UnitMap B G f) (P : 𝟙_ _ ⟶ G.X)
    (fixes : P.left ≫ G.q.left ≫ f = P.left ≫ G.q.left) : ∃ z, f = G.mulMap z := by
  obtain ⟨γ, _, _, -, act⟩ := hf
  have hp : P.left ≫ G.q.left ≫ G.A.hom = complexPoint L.val.toRingHom := by
    rw [G.cartesian.isPullback.w, ← Category.assoc, Over.w]
    exact Category.id_comp _
  have dom : IsSchemeTheoreticallyDominant (complexPoint L.val.toRingHom) :=
    ModelDescent.isSchemeTheoreticallyDominant_specMap _
      (L.val.injective.comp (IsFractionRing.injective (𝓞 L) L))
  have base : baseAut (γ.restrictNormal L) = 𝟙 _ := by
    apply ext_of_isDominant (complexPoint L.val.toRingHom)
    rw [← hp, Category.comp_id]
    simpa only [Category.assoc, act.1.over] using fixes =≫ G.A.hom
  obtain ⟨z, hz, -⟩ := G.exists_unique_scalar (base ▸ act.1)
  exact ⟨z, hz⟩

namespace HasFormula
variable (H : HasFormula B G)
include H

private lemma scalar_finite_order {z : 𝓞 (field B)} (hz : UnitMap B G (G.mulMap z)) :
    IsOfFinOrder z := by
  have := H.unit_isIso hz
  let u : H.unitGroup := ⟨asIso (G.mulMap z), hz⟩
  have hp (m : ℕ) : (u ^ m).val.hom = G.mulMap (z ^ m) := by
    induction m with
    | zero => rw [pow_zero, pow_zero, G.mulMap_one]; rfl
    | succ m ih =>
      rw [pow_succ', pow_succ z, G.mulMap_mul]
      change (u ^ m).val.hom ≫ G.mulMap z = _
      rw [ih]
  obtain ⟨m, hm, hu⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite u)
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, G.mulMap_injective ?_⟩
  rw [← hp, hu, G.mulMap_one]
  rfl

/-- Agreement on one full level at least three gives equality on the entire
integral model, including the other arithmetic fibres. -/
theorem unique_of_level {n : ℕ} (hn : 3 ≤ n) (hf : UnitMap B G f) (hg : UnitMap B G g)
    (he : ∀ P : 𝟙_ _ ⟶ G.X, n • P = 0 → P.left ≫ G.q.left ≫ f = P.left ≫ G.q.left ≫ g) :
    f = g := by
  obtain ⟨i, hi, gi, ig⟩ := H.unit_inverse hg
  obtain ⟨P, hP, ann, -⟩ := generator_of_free (G.complex_free n (by omega))
  have fixed : P.left ≫ G.q.left ≫ f ≫ i = P.left ≫ G.q.left := by
    rw [reassoc_of% he P hP, gi, Category.comp_id]
  have unit := hf.comp hi
  obtain ⟨z, hz⟩ := scalar_of_fixed_point unit P fixed
  rw [hz] at unit fixed
  rw [G.complexPoint_mulMap] at fixed
  have hfix : z • P = P := G.cartesian.pointEquiv.injective (Over.OverMorphism.ext fixed)
  have one := eq_one_of_congruent_root hn (H.scalar_finite_order unit)
    ((ann (z - 1)).mp (by rw [sub_smul, one_smul, hfix, sub_self]))
  rw [one, G.mulMap_one] at hz
  calc f = (f ≫ i) ≫ g := by rw [Category.assoc, ig, Category.comp_id]
    _ = g := by rw [hz, Category.id_comp]

#print axioms unique_of_level
end HasFormula
end TorsionFields.Geometry.CMModel
