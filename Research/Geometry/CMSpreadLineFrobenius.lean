import Research.Geometry.CMSpreadLine
import Lib.General.Geometry.SerreTheorem

/-! The Frobenius multiplier of a line defined over the residue field. -/
noncomputable section
namespace TorsionFields.Geometry.CMModel
open AlgebraicGeometry CategoryTheory New New.ModelDescent New.Variety
set_option maxHeartbeats 800000

variable {k : Type} [Field k] {p h : ℕ} [Fact p.Prime] [CharP k p]

private theorem absFrobenius_base (X : Over (Spec (.of k))) :
    absFrobenius (l := p) h X ≫ X.hom = X.hom ≫ specMap (iterateFrobenius k p h) := by
  let T := Over.mk (𝟙 (Spec (.of k)))
  have he := comp_absFrobenius (l := p) h T (B := .of k) (𝟙 _)
  rw [Category.id_comp, Category.comp_id] at he
  rw [absFrobenius_comm (l := p) h X T X.hom, he]
  exact congrArg (fun f : k →+* k => X.hom ≫ specMap f)
    (RingHom.ext fun x => (iterateFrobenius_def p h x).symm)

variable {R O : Type} [CommRing R] [Ring O] {i : R →+* k}
  {A : Over (Spec (.of R))} [AddObj A] [ModuleObj O A]
  {X : Over (Spec (.of k))} [AddObj X] [ModuleObj O X]
  {r : (Over.map (specMap i)).obj X ⟶ A}

/-- The descended line has the expected multiplier for *any* relative Frobenius
whose twist projection fixes its field of definition. -/
theorem pull_residue_picClass_of_frobenius (hr : IsGroupBaseChange (R := O) _ r)
    {ι : Type} {N : LineBundle A.left ι} (emb : N.IsProjEmbedding A.hom)
    {F : X ⟶ X} {π : X.left ⟶ X.left} (fix : π ≫ r.left = r.left)
    (frob : F.left ≫ π = absFrobenius (l := p) h X) :
    Pic.pull F.left (N.pull r.left).picClass = p ^ h • (N.pull r.left).picClass := by
  have eq : F.left ≫ r.left = absFrobenius (l := p) h X ≫ r.left := by
    rw [← frob, Category.assoc, fix]
  rw [picClass_pull_absFrobenius (l := p) h X (emb.of_isPullback hr.isPullback).isLinearSystem,
    Pic.pull_picClass, ← LineBundle.pull_comp, ← LineBundle.pull_comp, eq]

/-- Construct the linear endomorphism over the geometric field, and its cartesian twist
projection, when `p ^ h` fixes the coefficients. In particular every projective line
defined over the smaller ring has pullback multiplier `p ^ h` on the geometric group. -/
theorem exists_residue_line_frobenius (hr : IsGroupBaseChange (R := O) _ r)
    (fixed : ∀ a : R, i a ^ (p ^ h) = i a) :
    ∃ (F : X ⟶ X) (_ : IsLinear (R := O) F) (π : X.left ⟶ X.left),
      IsPullback π X.hom X.hom (specMap (iterateFrobenius k p h)) ∧
      π ≫ r.left = r.left ∧ F.left ≫ π = absFrobenius (l := p) h X ∧
      ∀ {ι : Type} (N : LineBundle A.left ι), N.IsProjEmbedding A.hom →
        Pic.pull F.left (N.pull r.left).picClass = p ^ h • (N.pull r.left).picClass := by
  let s := specMap (iterateFrobenius k p h)
  have base : s ≫ specMap i = specMap i :=
    spMap_comp_eq (g := iterateFrobenius k p h) (RingHom.ext fun a =>
      (iterateFrobenius_def p h (i a)).trans (fixed a))
  let θ : Over.map (specMap i) ⟶ Over.map (specMap i) := {
    app T := Over.homMk (absFrobenius (l := p) h T) (by
      change absFrobenius (l := p) h T ≫ T.hom ≫ specMap i = T.hom ≫ specMap i
      rw [← Category.assoc, absFrobenius_base, Category.assoc, base])
    naturality T U f := Over.OverMorphism.ext (absFrobenius_comm (l := p) h T U f.left).symm }
  have : IsLinear (R := O) (𝟙 A) := ⟨fun _ => Category.comp_id _⟩
  obtain ⟨F, law, lin, _⟩ := hr.exists_hom_baseChange hr θ (𝟙 A)
  have act : F.left ≫ r.left = absFrobenius (l := p) h X ≫ r.left := by
    have e := law (𝟙 X)
    rw [Category.id_comp, Category.comp_id, IsGroupBaseChange.pointEquiv_apply,
      IsGroupBaseChange.pointEquiv_apply, CategoryTheory.Functor.map_id, Category.id_comp] at e
    exact congrArg CommaMorphism.left e
  have w : r.left ≫ A.hom = (X.hom ≫ s) ≫ specMap i := by
    rw [Category.assoc, base]; exact hr.isPullback.w
  let π := hr.isPullback.lift r.left (X.hom ≫ s) w
  have fix : π ≫ r.left = r.left := hr.isPullback.lift_fst ..
  have proj : π ≫ X.hom = X.hom ≫ s := hr.isPullback.lift_snd ..
  have twist : IsPullback π X.hom X.hom s := by
    apply IsPullback.of_right _ proj hr.isPullback
    rw [fix, base]
    exact hr.isPullback
  have frob : F.left ≫ π = absFrobenius (l := p) h X := by
    apply hr.isPullback.hom_ext
    · rw [Category.assoc, fix, act]
    · rw [Category.assoc, proj, ← Category.assoc, Over.w, absFrobenius_base]
  exact ⟨F, lin, π, twist, fix, frob, fun _ emb =>
    pull_residue_picClass_of_frobenius hr emb fix frob⟩

omit [Fact p.Prime] [CharP k p] in
/-- For any power of the residue cardinality the coefficient hypothesis is automatic. -/
theorem residue_frobenius_fixed {κ : Type} [Field κ] [Finite κ] (j : κ →+* k)
    {m : ℕ} (card : p ^ h = Nat.card κ ^ m) (a : κ) : j a ^ (p ^ h) = j a := by
  let _ := Fintype.ofFinite κ
  rw [card, Nat.card_eq_fintype_card, ← map_pow, FiniteField.pow_card_pow]

#print axioms pull_residue_picClass_of_frobenius
#print axioms exists_residue_line_frobenius
#print axioms residue_frobenius_fixed
end TorsionFields.Geometry.CMModel
