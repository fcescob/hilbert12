import Research.Geometry.CMComparisons

/-! Relative Frobenius followed by an integral comparison, on a marked special fibre. -/
noncomputable section
namespace TorsionFields.Geometry.CMModel
open AlgebraicGeometry CategoryTheory NumberField New New.Variety
set_option maxHeartbeats 1000000

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]

/-- The absolute Frobenius is a semilinear morphism of the order group, over the
same power of Frobenius on the coefficient field. -/
theorem relativeLinear_absFrobenius (O : Type) [Ring O] (h : ℕ)
    (X : Over (Spec (.of k))) [AddObj X] [ModuleObj O X] :
    RelativeLinear O X X (specMap (iterateFrobenius k p h)) (absFrobenius (l := p) h X) := by
  let s := specMap (iterateFrobenius k p h)
  have base (T : Over (Spec (.of k))) : absFrobenius (l := p) h T ≫ T.hom = T.hom ≫ s := by
    let U := Over.mk (𝟙 (Spec (.of k)))
    have he := comp_absFrobenius (l := p) h U (B := .of k) (𝟙 _)
    rw [Category.id_comp, Category.comp_id] at he
    rw [absFrobenius_comm (l := p) h T U T.hom, he]
    exact congrArg (fun f : k →+* k => T.hom ≫ specMap f)
      (RingHom.ext fun x => (iterateFrobenius_def p h x).symm)
  refine ⟨base X, fun {T} => ?_⟩
  let u : (Over.map s).obj T ⟶ T := Over.homMk _ (base T)
  let v : (Over.map s).obj X ⟶ X := Over.homMk _ (base X)
  have eq : (fun x : T ⟶ X => (Over.map s).map x ≫ v) = fun x => u ≫ x := by
    funext x
    exact Over.OverMorphism.ext (absFrobenius_comm (l := p) h T X x.left).symm
  change IsLinearMap O (fun x : T ⟶ X => (Over.map s).map x ≫ v)
  rw [eq]
  exact ⟨comp_add u, fun a x => ModuleObj.comp_smul u a x⟩

private lemma absFrobenius_zero_eq (X : Over (Spec (.of k))) :
    absFrobenius (l := p) 0 X = 𝟙 _ := by
  apply hom_ext_of_points
  intro B t
  have hp : (p : B) = 0 := natCast_eq_zero_of_over_charP (t ≫ X.hom)
  have e : frobPow hp 0 = RingHom.id B := by
    ext x
    change x ^ (p ^ 0) = x
    rw [pow_zero, pow_one]
  rw [comp_absFrobenius, e, show specMap (RingHom.id B) = 𝟙 _ from Spec.map_id B,
    Category.id_comp, Category.comp_id]

private lemma absFrobenius_step (X : Over (Spec (.of k))) (h : ℕ) :
    absFrobenius (l := p) h X ≫ absFrobenius (l := p) 1 X = absFrobenius (l := p) (h + 1) X := by
  apply hom_ext_of_points
  intro B t
  have hp : (p : B) = 0 := natCast_eq_zero_of_over_charP (t ≫ X.hom)
  have e : (frobPow hp 1).comp (frobPow hp h) = frobPow hp (h + 1) := by
    ext x
    change (x ^ (p ^ h)) ^ (p ^ 1) = x ^ (p ^ (h + 1))
    rw [pow_one, pow_succ p, pow_mul]
  rw [← Category.assoc, comp_absFrobenius, Category.assoc, comp_absFrobenius,
    comp_absFrobenius, ← Category.assoc, ModelDescent.spMap_comp_eq e]

namespace Comparisons
variable {K L E : Type} [Field K] [Field L] [NumberField L] [Algebra K L]
  [Field E] [CMType E] {η : L →+* ℂ} {G : GoodModel E L η}
  (C : Comparisons K G) (σ : Gal(L/K))

/-- The two comparison maps on arbitrarily marked fibres are still companions,
with the very same integer multiplier as on the integral model. -/
theorem exists_fibre_companions {S : Scheme.{0}} {b b' : S ⟶ Base L}
    {X Y : Over S} [AddObj X] [ModuleObj (𝓞 E) X] [AddObj Y] [ModuleObj (𝓞 E) Y]
    {q : (Over.map b).obj X ⟶ G.A} {r : (Over.map b').obj Y ⟶ G.A}
    (hq : IsGroupBaseChange (R := 𝓞 E) _ q) (hr : IsGroupBaseChange (R := 𝓞 E) _ r)
    (e : b ≫ baseAut σ = b') :
    ∃ (c : Y ⟶ X) (d : X ⟶ Y), IsLinear (R := 𝓞 E) c ∧ IsLinear (R := 𝓞 E) d ∧
      c.left ≫ q.left = r.left ≫ C.back σ ∧ d.left ≫ r.left = q.left ≫ C.forth σ ∧
      c ≫ d = C.m σ • 𝟙 Y ∧ d ≫ c = C.m σ • 𝟙 X := by
  have ei : b' ≫ baseAut σ⁻¹ = b := by
    rw [← e, Category.assoc, ← baseAut_mul, mul_inv_cancel, baseAut_one, Category.comp_id]
  obtain ⟨c, ⟨lc, hc⟩, _⟩ := (C.back_linear σ).lift hr hq ei
  obtain ⟨d, ⟨ld, hd⟩, _⟩ := (C.forth_linear σ).lift hq hr e
  refine ⟨c, d, lc, ld, hc, hd, ?_, ?_⟩
  · apply hr.pointEquiv.injective
    apply Over.OverMorphism.ext
    change (c.left ≫ d.left) ≫ r.left = (C.m σ • 𝟙 Y).left ≫ r.left
    rw [Category.assoc, hd, ← Category.assoc, hc, Category.assoc, C.back_forth, hr.nsmul_id_comp]
  · apply hq.pointEquiv.injective
    apply Over.OverMorphism.ext
    change (d.left ≫ c.left) ≫ q.left = (C.m σ • 𝟙 X).left ≫ q.left
    rw [Category.assoc, hc, ← Category.assoc, hd, Category.assoc, C.forth_back, hq.nsmul_id_comp]

variable {b : Spec (.of k) ⟶ Base L} {X : Over (Spec (.of k))} [AddObj X] [ModuleObj (𝓞 E) X]
  {q : (Over.map b).obj X ⟶ G.A}

/-- Compare the conjugate fibre with the original fibre after one Frobenius step.
The twist is the actual pullback along Frobenius on `k`, even if `X` is only marked. -/
theorem exists_compare_frobenius (hq : IsGroupBaseChange (R := 𝓞 E) _ q)
    (e : specMap (iterateFrobenius k p 1) ≫ b = b ≫ baseAut σ) :
    let s := specMap (iterateFrobenius k p 1)
    let Y := (Over.pullback s).obj X
    ∃ (F : X ⟶ X) (f : X ⟶ Y) (c : Y ⟶ X) (d : X ⟶ Y),
      IsLinear (R := 𝓞 E) F ∧ IsLinear (R := 𝓞 E) f ∧
      IsLinear (R := 𝓞 E) c ∧ IsLinear (R := 𝓞 E) d ∧
      F.left ≫ q.left = absFrobenius (l := p) 1 X ≫ q.left ≫ C.back σ ∧
      f.left ≫ Limits.pullback.fst X.hom s = absFrobenius (l := p) 1 X ∧
      c ≫ d = C.m σ • 𝟙 Y ∧ d ≫ c = C.m σ • 𝟙 X ∧ f ≫ c = F := by
  let s := specMap (iterateFrobenius k p 1)
  have hg := isGroupBaseChange_counit (O := 𝓞 E) (A := X) s
  obtain ⟨f, ⟨lf, hf⟩, _⟩ := (relativeLinear_absFrobenius (p := p) (𝓞 E) 1 X).factor hg
  obtain ⟨r, hr, hrg⟩ := ModelDescent.compose_linear_base_changes e hg hq
  obtain ⟨c, d, lc, ld, hc, _, cd, dc⟩ := C.exists_fibre_companions σ hq hr rfl
  have lin : IsLinear (R := 𝓞 E) (f ≫ c) := by
    constructor
    intro a
    rw [← Category.assoc, IsLinear.smul_id_comp, IsLinear.smul_comp]
  refine ⟨f ≫ c, f, c, d, lin, lf, lc, ld, ?_, hf, cd, dc, rfl⟩
  rw [Over.comp_left, Category.assoc, hc, hrg, Category.assoc, ← Category.assoc, hf]

omit [AddObj X] [ModuleObj (𝓞 E) X] in
/-- Absolute Frobenius commutes with every geometric endomorphism. Consequently
the iterated comparison is exactly the power of the integral comparison. -/
theorem compare_frobenius_pow {F : X ⟶ X}
    (hF : F.left ≫ q.left = absFrobenius (l := p) 1 X ≫ q.left ≫ C.back σ) (h : ℕ) :
    (End.of F ^ h).left ≫ q.left =
      absFrobenius (l := p) h X ≫ q.left ≫ End.of (C.back σ) ^ h := by
  induction h with
  | zero =>
    rw [pow_zero, pow_zero, End.one_def, End.one_def, Over.id_left, absFrobenius_zero_eq,
      Category.id_comp, Category.id_comp, Category.comp_id]
  | succ h ih =>
    rw [pow_succ, End.mul_def, pow_succ, End.mul_def, Over.comp_left]
    change (F.left ≫ (End.of F ^ h).left) ≫ q.left =
      _ ≫ q.left ≫ C.back σ ≫ End.of (C.back σ) ^ h
    rw [Category.assoc, ih, ← Category.assoc, ← absFrobenius_comm (l := p) h X X F.left,
      Category.assoc, ← Category.assoc F.left, hF, Category.assoc, Category.assoc,
      ← Category.assoc, absFrobenius_step]

/-- A scalar return on the integral model gives the same scalar times the specified
geometric Frobenius. The scalar and Frobenius identities suffice; no further order
condition on `σ` is needed. -/
theorem compare_frobenius_pow_scalar (hq : IsGroupBaseChange (R := 𝓞 E) _ q)
    {F : X ⟶ X} (hF : F.left ≫ q.left = absFrobenius (l := p) 1 X ≫ q.left ≫ C.back σ)
    {a : 𝓞 E} {h : ℕ} (ha : End.of (C.back σ) ^ h = (a • 𝟙 G.A).left)
    {F' : X ⟶ X} (hF' : F'.left ≫ q.left = absFrobenius (l := p) h X ≫ q.left) :
    End.of F ^ h = F' ≫ (a • 𝟙 X) := by
  apply hq.pointEquiv.injective
  apply Over.OverMorphism.ext
  change (End.of F ^ h).left ≫ q.left = (F'.left ≫ (a • 𝟙 X).left) ≫ q.left
  rw [C.compare_frobenius_pow σ hF, ha, Category.assoc, hq.smul_id_comp,
    ← Category.assoc F'.left, hF', Category.assoc]

#print axioms relativeLinear_absFrobenius
#print axioms exists_fibre_companions
#print axioms exists_compare_frobenius
#print axioms compare_frobenius_pow
#print axioms compare_frobenius_pow_scalar
end Comparisons
end TorsionFields.Geometry.CMModel
