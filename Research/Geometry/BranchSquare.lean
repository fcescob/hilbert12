import Research.Geometry.VerticalBranch
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! Coprime lifting on underlying points and the resulting branch-value inclusion. -/
namespace TorsionFields.Geometry.VerticalBranch
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CoprimeLifting

variable {k : Type} [Field k] [Infinite k] {X : Scheme.{0}} [IsIntegral X]
  (π : X ⟶ Spec (CommRingCat.of k))
  (hn : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
  (f g : X ⟶ X) [IsFinite f] [IsFinite g] [IsDominant f] [IsDominant g]
  (comm : f ≫ g = g ≫ f) (cop : (degree f).Coprime (degree g))

include π hn comm cop

/-- Lift compatible scheme points, without any condition on their residue extensions. -/
theorem square_points {x u : X} (h : f x = g u) :
    ∃ w : X, g w = x ∧ f w = u := by
  -- A prime of κ(x) ⊗[κ(f x)] κ(u) gives a common residue extension.
  obtain ⟨z, hx, hu⟩ := Scheme.Pullback.exists_preimage_pullback x u h
  let Ω := AlgebraicClosure ((pullback f g).residueField z)
  let P : Spec (CommRingCat.of Ω) ⟶ pullback f g :=
    Spec.map (CommRingCat.ofHom (algebraMap ((pullback f g).residueField z) Ω)) ≫
      (pullback f g).fromSpecResidueField z
  obtain ⟨W, hWg, hWf⟩ := CoprimeLifting.square π hn f g g f comm.symm cop
    (P ≫ pullback.fst f g) (P ≫ pullback.snd f g)
    (by simp only [Category.assoc, pullback.condition])
  let p : Spec (CommRingCat.of Ω) := default
  have hp : P p = z := Scheme.fromSpecResidueField_apply z _
  refine ⟨W p, ?_, ?_⟩
  · change (W ≫ g) p = x
    rw [hWg, Scheme.Hom.comp_apply, hp, hx]
  · change (W ≫ f) p = u
    rw [hWf, Scheme.Hom.comp_apply, hp, hu]

/-- A branch value of `g` outside the branch of `f` pulls back under `f` only
    to branch values of `g`. The composition criteria are at height-one values. -/
theorem preimage_branch_sdiff
    (hf : ∀ x : X, HeightOne (f x) ↔ HeightOne x)
    (hfg : ∀ w : X, HeightOne ((f ≫ g) w) →
      (Clear (f ≫ g) w ↔ Clear f w ∧ Clear g (f w)))
    (hgf : ∀ w : X, HeightOne ((g ≫ f) w) →
      (Clear (g ≫ f) w ↔ Clear g w ∧ Clear f (g w))) :
    f ⁻¹' (branch g \ branch f) ⊆ branch g := by
  rintro x ⟨⟨hy, u, hu, hgu⟩, h⟩
  obtain ⟨w, hwg, hwf⟩ := square_points π hn f g comm cop hu.symm
  refine ⟨(hf x).mp hy, w, hwg, ?_⟩
  intro hgw
  have hfx := (notMem_branch_iff hy).mp h x rfl
  have hw : HeightOne ((g ≫ f) w) := by rwa [Scheme.Hom.comp_apply, hwg]
  have hc := (hgf w hw).mpr ⟨hgw, by rwa [hwg]⟩
  rw [← comm] at hw hc
  apply hgu
  rw [← hwf]
  exact ((hfg w hw).mp hc).2

end TorsionFields.Geometry.VerticalBranch

#print axioms TorsionFields.Geometry.VerticalBranch.square_points
#print axioms TorsionFields.Geometry.VerticalBranch.preimage_branch_sdiff
