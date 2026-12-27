import Research.Geometry.CMScalarFactor
import Research.Geometry.CMScalarComposite

/-! Divide a conjugate comparison on the integral model, then recover its
prescribed values on all complex torsion by divisibility. -/
noncomputable section
namespace TorsionFields.Geometry.CMModel
open AlgebraicGeometry CategoryTheory NumberField New
open scoped MonoidalCategory
set_option maxHeartbeats 900000

variable {E L : Type} [Field E] [CMType E] [Field L] [NumberField L] {η : L →+* ℂ}
  (G : GoodModel E L η)

lemma GoodModel.complexPoint_mulMap (a : 𝓞 E) (x : ComplexPoint G.X) :
    x.left ≫ G.q.left ≫ G.mulMap a = (a • x).left ≫ G.q.left := by
  rw [GoodModel.mulMap, ← G.cartesian.smul_id_comp, ← Category.assoc, ← Over.comp_left,
    ModuleObj.comp_smul, Category.comp_id]

lemma GoodModel.complexPoint_divisible {m : ℕ} (hm : 0 < m) (x : ComplexPoint G.X) :
    ∃ y : ComplexPoint G.X, m • y = x := by
  obtain ⟨z, rfl⟩ := G.u.surjective x
  refine ⟨G.u.expMap ((m : ℂ)⁻¹ • z), ?_⟩
  rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hm.ne'), one_smul]

namespace Comparisons
variable {K : Type} [Field K] [Algebra K L] {G} (C : Comparisons K G) (σ : Gal(L/K))
  (a : 𝓞 E) (F : ComplexPoint G.X → (Spec (.of ℂ) ⟶ G.A.left))

/-- The factor through the comparison is unique: after composing with its
companion, multiplication by the common denominator cancels on the source. -/
lemma factor_ext {f g : G.A.left ⟶ G.A.left}
    (hf : RelativeLinear (𝓞 E) G.A G.A (baseAut σ) f)
    (hg : RelativeLinear (𝓞 E) G.A G.A (baseAut σ) g)
    (h : f ≫ C.back σ = g ≫ C.back σ) : f = g := by
  have epi := G.mulMap_epi (a := (C.m σ : 𝓞 E)) (Nat.cast_ne_zero.mpr (C.pos σ).ne')
  rw [G.mulMap_natCast] at epi
  apply (cancel_epi (C.m σ • 𝟙 G.A).left).mp
  rw [hf.nsmul_comp, hg.nsmul_comp, ← C.back_forth, ← Category.assoc, h, Category.assoc]

/-- An assignment on complex torsion preserving annihilators and yielding
`[a]` after the backward comparison produces a unique integral relative map.
No compatibility between different torsion levels is needed for existence. -/
theorem existsUnique_factor_of_torsion
    (hback : ∀ n : ℕ, 0 < n → ∀ x : ComplexPoint G.X, n • x = 0 →
      F x ≫ C.back σ = (a • x).left ≫ G.q.left)
    (htors : ∀ n : ℕ, 0 < n → ∀ x : ComplexPoint G.X, n • x = 0 →
      F x ≫ (n • 𝟙 G.A).left = (complexPoint η ≫ baseAut σ) ≫ (0 : 𝟙_ _ ⟶ G.A).left) :
    ∃! f : G.A.left ⟶ G.A.left, RelativeLinear (𝓞 E) G.A G.A (baseAut σ) f ∧
      f ≫ C.back σ = G.mulMap a := by
  let p : (Over.map (baseAut σ)).obj ((Over.pullback (baseAut σ)).obj G.A) ⟶ G.A :=
    (Over.mapPullbackAdj (baseAut σ)).counit.app G.A
  have hp : IsGroupBaseChange (R := 𝓞 E) (baseAut σ) p := Variety.isGroupBaseChange_counit _
  have rel := (G.mulMap_linear a).comp (C.forth_linear σ)
  rw [Category.id_comp] at rel
  obtain ⟨d, ⟨ld, hd⟩, _⟩ := rel.factor hp
  have kill (x : ComplexPoint G.X) (hx : C.m σ • x = 0) : G.cartesian.pointEquiv x ≫ d = 0 := by
    apply hp.pointEquiv.injective
    rw [map_zero]
    apply Over.OverMorphism.ext
    change ((x.left ≫ G.q.left) ≫ d.left) ≫ p.left =
      (0 : (Over.map (baseAut σ)).obj ((Over.map (complexPoint η)).obj (𝟙_ _)) ⟶ G.A).left
    rw [Category.assoc, hd, ← Category.assoc, Category.assoc x.left G.q.left,
      G.complexPoint_mulMap, ← hback _ (C.pos σ) x hx, Category.assoc, C.back_forth,
      htors _ (C.pos σ) x hx]
    simp [Hom.zero_def]
  obtain ⟨g, ⟨hg, hgd⟩, _⟩ := existsUnique_linear_factor_of_complex_torsion G.cartesian
    (C.pos σ) d kill
  let f := g.left ≫ p.left
  have hf : RelativeLinear (𝓞 E) G.A G.A (baseAut σ) f := by
    simpa only [Category.id_comp] using
      (RelativeLinear.of_linear (𝓞 E) g).comp (RelativeLinear.of_baseChange hp)
  have mul : (C.m σ • 𝟙 G.A).left ≫ f = G.mulMap a ≫ C.forth σ := by
    unfold f
    rw [← Category.assoc, ← Over.comp_left, nsmul_comp, Category.id_comp, hgd, hd]
  have fb : f ≫ C.back σ = G.mulMap a := by
    have epi := G.mulMap_epi (a := (C.m σ : 𝓞 E)) (Nat.cast_ne_zero.mpr (C.pos σ).ne')
    rw [G.mulMap_natCast] at epi
    apply (cancel_epi (C.m σ • 𝟙 G.A).left).mp
    rw [← Category.assoc, mul, Category.assoc, C.forth_back, (G.mulMap_linear a).nsmul_comp]
  exact ⟨f, ⟨hf, fb⟩, fun h ⟨hh, eh⟩ ↦ C.factor_ext σ hh hf (eh.trans fb.symm)⟩

/-- To compare the factor with the prescription at `x`, first compare at a
`C.m σ`-division point of `x`, then apply the companion. This also handles
torsion at primes dividing the denominator. -/
theorem factor_eq_on_torsion
    (hback : ∀ n : ℕ, 0 < n → ∀ x : ComplexPoint G.X, n • x = 0 →
      F x ≫ C.back σ = (a • x).left ≫ G.q.left)
    (hmul : ∀ n : ℕ, 0 < n → ∀ x : ComplexPoint G.X, n • x = 0 → ∀ m : ℕ, 0 < m →
      F (m • x) = F x ≫ (m • 𝟙 G.A).left)
    {f : G.A.left ⟶ G.A.left} (hf : RelativeLinear (𝓞 E) G.A G.A (baseAut σ) f)
    (he : f ≫ C.back σ = G.mulMap a)
    (n : ℕ) (hn : 0 < n) (x : ComplexPoint G.X) (hx : n • x = 0) :
    x.left ≫ G.q.left ≫ f = F x := by
  obtain ⟨y, hy⟩ := G.complexPoint_divisible (C.pos σ) x
  have hny : (n * C.m σ) • y = 0 := by rw [mul_smul, hy, hx]
  have pos := Nat.mul_pos hn (C.pos σ)
  have same : y.left ≫ G.q.left ≫ f ≫ C.back σ = F y ≫ C.back σ := by
    rw [he, G.complexPoint_mulMap, hback _ pos y hny]
  have div : y.left ≫ G.q.left ≫ (C.m σ • 𝟙 G.A).left = x.left ≫ G.q.left := by
    simpa only [G.mulMap_natCast, Nat.cast_smul_eq_nsmul, hy] using
      G.complexPoint_mulMap (C.m σ) y
  rw [← Category.assoc, ← div, Category.assoc, Category.assoc, hf.nsmul_comp,
    ← hy, hmul _ pos y hny _ (C.pos σ)]
  simpa only [Category.assoc, C.back_forth] using congrArg (· ≫ C.forth σ) same

#print axioms factor_ext
#print axioms existsUnique_factor_of_torsion
#print axioms factor_eq_on_torsion
end Comparisons
end TorsionFields.Geometry.CMModel
