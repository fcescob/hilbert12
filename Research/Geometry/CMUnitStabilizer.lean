import Research.Geometry.CMFormula

/-! Detect the kernel of the corrected norm by the action of unit maps on torsion. -/
noncomputable section
namespace TorsionFields.Geometry.CMModel
open AlgebraicGeometry CategoryTheory NumberField New CMReflex
open scoped Classical MonoidalCategory nonZeroDivisors
set_option maxHeartbeats 1300000

/-- The absolute norm of the numerator of the inverse ideal clears all finite
denominators. Being a rational integer, this correction is balanced. -/
theorem exists_integral_balanced_multiple {E : Type} [Field E] [NumberField E]
    (x : FiniteIdeleGroup E) :
    ∃ a : Eˣ, Balanced a ∧ Integral (x * (IdeleGroup.principalIdele E a).2) := by
  let I := FiniteIdeleGroup.fractionalIdeal x
  let J := (I⁻¹ : (FractionalIdeal (𝓞 E)⁰ E)ˣ).val
  let n := J.num.absNorm
  have hn : n ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr
    (FractionalIdeal.num_eq_zero_iff.not.mpr (Units.ne_zero I⁻¹))
  let a := Units.mk0 (n : E) (Nat.cast_ne_zero.mpr hn)
  have he : FiniteIdeleGroup.fractionalIdeal (IdeleGroup.principalIdele E a).2 =
      toPrincipalIdeal (𝓞 E) E a := IdeleGroup.fractionalIdeal_principalIdele a
  have ha : (toPrincipalIdeal (𝓞 E) E a).val ≤ J := by
    rw [coe_toPrincipalIdeal, FractionalIdeal.spanSingleton_le_iff_mem]
    exact J.num_le ((IsLocalization.mem_coeSubmodule _ _).mpr ⟨_, J.num.absNorm_mem, map_natCast _ _⟩)
  refine ⟨a, fun i j ↦ ?_, ?_⟩
  · change ‖i (n : E)‖ = ‖j (n : E)‖
    rw [map_natCast, map_natCast]
  · rw [integral_iff_fractionalIdeal_le_one, map_mul, he, Units.val_mul]
    exact (mul_le_mul_right ha I.val).trans_eq I.mul_inv

section Action
variable {K : Type} [Field K] [Algebra K ℂ] {L : IntermediateField K ℂ}
  [NumberField L] [IsGalois K L] {E : Type} [Field E] [CMType E]
  {G : GoodModel E L L.val.toRingHom} {f : G.A.left ⟶ G.A.left}
  {x : FiniteIdeleGroup E} {hx : Integral x}

/-- An action with trivial Galois part must have a principal finite multiplier:
its scalar on the model is detected at every level by a single generator. -/
theorem Acts.exists_principal_of_one (hf : Acts G 1 x hx f) :
    ∃ a : Eˣ, x = (IdeleGroup.principalIdele E a).2 := by
  have hs : (1 : Gal(ℂ/K)).restrictNormal L = 1 := map_one (AlgEquiv.restrictNormalHom L)
  have hl := hf.1
  rw [hs, baseAut_one] at hl
  obtain ⟨a, he, _⟩ := G.exists_unique_scalar hl
  have red (n : ℕ) (hn : n ≠ 0) : residueMod x n hx hn = Ideal.Quotient.mk _ a := by
    obtain ⟨P, hP, ann, _⟩ := generator_of_free (G.complex_free n (Nat.pos_of_ne_zero hn))
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (residueMod x n hx hn)
    have hp := hf.2 n hn P hP
    have sp : specMap (1 : Gal(ℂ/K)).toRingHom = 𝟙 _ := Spec.map_id _
    rw [he, G.complexPoint_mulMap, sp, Category.id_comp, residueAction_eq_smul _ _ _ hb.symm] at hp
    have hab : a • P = b • P := G.cartesian.pointEquiv.injective (Over.OverMorphism.ext hp)
    rw [← hb, Ideal.Quotient.eq, Ideal.mem_span_singleton, ← ann, sub_smul, hab, sub_self]
  by_cases ha : a = 0
  · -- A multiplier vanishing at every level would be idempotent, hence the identity in the group.
    have hxx : x * x = x := eq_of_residueMod_eq (hx.mul hx) hx fun n hn ↦ by
      rw [residueMod_mul hx hx, red, ha, map_zero, mul_zero]
    exact ⟨1, by rw [map_one, Prod.snd_one]; exact mul_left_cancel (hxx.trans (mul_one x).symm)⟩
  · have hval : (toUnit a ha).val = algebraMap (𝓞 E) E a := rfl
    exact ⟨toUnit a ha, eq_of_residueMod_eq hx (.principal hval) fun n hn ↦
      (red n hn).trans (residueMod_principal hval hn).symm⟩

/-- Agreement at the origin identifies the map of bases. Hence agreement with
`γ` on all torsion upgrades the given relative linearity to an action by `(γ,1)`. -/
theorem Acts.of_agree_torsion {δ : Gal(ℂ/K)} (hf : Acts G δ x hx f) (γ : Gal(ℂ/K))
    (h : ∀ n : ℕ, n ≠ 0 → ∀ P : 𝟙_ _ ⟶ G.X, n • P = 0 →
      P.left ≫ G.q.left ≫ f = specMap γ.toRingHom ≫ P.left ≫ G.q.left) : Acts G γ 1 .one f := by
  let P : 𝟙_ _ ⟶ G.X := 0
  have hp : P.left ≫ G.q.left ≫ G.A.hom = complexPoint L.val.toRingHom := by
    rw [G.cartesian.isPullback.w, ← Category.assoc, Over.w]
    exact Category.id_comp _
  have he : complexPoint L.val.toRingHom ≫ baseAut (δ.restrictNormal L) =
      complexPoint L.val.toRingHom ≫ baseAut (γ.restrictNormal L) := by
    calc
      _ = (P.left ≫ G.q.left ≫ G.A.hom) ≫ baseAut (δ.restrictNormal L) := by rw [hp]
      _ = (P.left ≫ G.q.left ≫ f) ≫ G.A.hom := by simp only [Category.assoc, hf.1.over]
      _ = _ := by
        rw [h 1 one_ne_zero P (smul_zero _), Category.assoc, Category.assoc,
          hp, specMap_complexPoint_restrictNormal]
  have hb : baseAut (δ.restrictNormal L) = baseAut (γ.restrictNormal L) := by
    rw [complexPoint_baseAut, complexPoint_baseAut] at he
    unfold baseAut
    apply congrArg specMap
    refine RingHom.ext fun a ↦ Subtype.ext (L.val.injective ?_)
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective he)) a
  refine ⟨hb ▸ hf.1, fun n hn Q hQ ↦ ?_⟩
  rw [residueAction_one, h n hn Q hQ]

end Action

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {B : Row K} [CMType (field B)]
  {L : IntermediateField K ℂ} [NumberField L] [IsGalois K L]
  {G : GoodModel (field B) L L.val.toRingHom}

/-- Realize a balanced integral multiple for `γ⁻¹` and compose with the given
map. The composite has trivial Galois part, so its multiplier is principal.
This argument does not require the given map to be invertible. -/
theorem HasFormula.corrects_one_of_unitMap (H : HasFormula B G) (hB : HalfRow B) (γ : Gal(ℂ/K))
    {f : G.A.left ⟶ G.A.left} (hf : UnitMap B G f)
    (h : ∀ n : ℕ, n ≠ 0 → ∀ P : 𝟙_ _ ⟶ G.X, n • P = 0 →
      P.left ≫ G.q.left ≫ f = specMap γ.toRingHom ≫ P.left ≫ G.q.left) : Corrects B γ 1 := by
  obtain ⟨_, _, _, _, act⟩ := hf
  obtain ⟨t, ht⟩ := recK_surjective (γ⁻¹.restrictNormal (KAb K))
  obtain ⟨a, ha, hx⟩ := exists_integral_balanced_multiple (finiteNorm B t.2)
  let x := finiteNorm B t.2 * (IdeleGroup.principalIdele (field B) a).2
  have hc : Corrects B γ⁻¹ x := ⟨t, a, ht, ha, rfl⟩
  obtain ⟨g, hg⟩ := H.realize γ⁻¹ x hx hc
  have comp : Acts G 1 x hx (f ≫ g) := by
    simpa only [mul_inv_cancel, one_mul] using (act.of_agree_torsion γ h).comp hg
  obtain ⟨b, hb⟩ := comp.exists_principal_of_one
  have hinv := (corrects_one_iff hB γ⁻¹).mpr (hc.exists_diagonal_of_principal hb)
  simpa only [inv_inv, inv_one] using hinv.inv

#print axioms exists_integral_balanced_multiple
#print axioms Acts.exists_principal_of_one
#print axioms Acts.of_agree_torsion
#print axioms HasFormula.corrects_one_of_unitMap
end TorsionFields.Geometry.CMModel
