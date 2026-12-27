import Research.Geometry.CMCertificate
import Research.Geometry.CMMarkedPoints
import Research.Geometry.CMCompareFactor

/-! Multiplicativity of the comparison action away from the support of a word.
The numerator of the comparison defect is cancelled by division on the same
torsion tower, not by assuming it is a unit at the test level. -/
noncomputable section
namespace TorsionFields.Geometry.CMModel.Comparisons
open AlgebraicGeometry CategoryTheory NumberField New
open scoped MonoidalCategory
set_option maxHeartbeats 1000000

variable {K E : Type} [Field K] [Algebra K ℂ] [Field E] [CMType E]
  {L : IntermediateField K ℂ} [NumberField L] [IsGalois K L]
  {G : GoodModel E L L.val.toRingHom} {C : Comparisons K G}
  {γ δ : Gal(ℂ/K)} {m n : ℕ} {a b r : 𝓞 E}

/-- The identity comparison need not be normalized to the identity map. -/
theorem ActsAway.one (ha : C.back 1 = G.mulMap a) : C.ActsAway 1 1 a := by
  intro d _ _ P _
  have res : (1 : Gal(ℂ/K)).restrictNormal L = 1 := map_one (AlgEquiv.restrictNormalHom L)
  have sp : specMap (1 : Gal(ℂ/K)).toRingHom = 𝟙 _ := Spec.map_id _
  rw [res, ha, sp, Category.id_comp, G.complexPoint_mulMap]

omit [IsGalois K L] in
/-- The order identity obtained by clearing the denominator of the defect. -/
private lemma clear_defect {σ τ : Gal(L/K)}
    (hr : (r : E) * (C.defect σ τ).val = (a : E) * (b : E)) :
    r * C.num σ τ = a * b * (C.m (σ * τ) : 𝓞 E) := by
  rw [defect, Units.val_div_eq_div_val, ← mul_div_assoc] at hr
  exact RingOfIntegers.ext ((div_eq_iff (toUnit _ (C.den_ne (σ * τ))).ne_zero).mp hr)

/-- A product of two comparisons acts by the defect-corrected scalar. No
additional primes are removed, even when the test level divides the defect. -/
theorem ActsAway.mul (ha : C.ActsAway γ m a) (hb : C.ActsAway δ n b)
    (hr : (r : E) * (C.defect (γ.restrictNormal L) (δ.restrictNormal L)).val =
      (a : E) * (b : E)) : C.ActsAway (γ * δ) (m * n) r := by
  intro d hd cop P hP
  let σ := γ.restrictNormal L
  let τ := δ.restrictNormal L
  obtain ⟨j, Q, hQ, rfl⟩ := G.exists_scalar_division_power P hP (C.num_ne σ τ)
  obtain ⟨hm, hn⟩ := Nat.coprime_mul_iff_right.mp cop
  have actδ := hb _ (pow_ne_zero j hd) (hn.pow_left j) Q hQ
  have actγ := ha _ (pow_ne_zero j hd) (hm.pow_left j) (b • Q) (by rw [smul_comm, hQ, smul_zero])
  have res : (γ * δ).restrictNormal L = σ * τ := map_mul (AlgEquiv.restrictNormalHom L) γ δ
  have sp : specMap (γ * δ).toRingHom = specMap γ.toRingHom ≫ specMap δ.toRingHom := by
    symm
    exact ModelDescent.spMap_comp_eq rfl
  have composed : specMap (γ * δ).toRingHom ≫ Q.left ≫ G.q.left ≫ C.back τ ≫ C.back σ =
      (a • b • Q).left ≫ G.q.left := by
    rw [sp, Category.assoc, reassoc_of% actδ, actγ]
  have scalar : (C.m (σ * τ) : 𝓞 E) • a • b • Q = r • C.num σ τ • Q := by
    rw [← mul_smul a b, ← mul_smul, mul_comm _ (a * b), ← mul_smul r, clear_defect hr]
  rw [res, ← reassoc_of% G.complexPoint_mulMap (C.num σ τ) Q, C.num_spec,
    reassoc_of% composed, G.complexPoint_mulMap, scalar]

#print axioms ActsAway.one
#print axioms ActsAway.mul
end TorsionFields.Geometry.CMModel.Comparisons
