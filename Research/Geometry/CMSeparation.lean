import Research.Geometry.CMBound
import Research.Geometry.CMEigenSection
import Research.Geometry.CMIsoDescent
import Research.Geometry.CMSectionLower
import Research.Geometry.CMSectionSpace

/-! A uniform separation estimate for additive morphisms. Dividing a map by
an invertible integer divides its quadratic section bound as well, at the
cost of symmetrizing the comparison line. This needs no intersection theory. -/
noncomputable section
namespace TorsionFields.Geometry.CMModel
open AlgebraicGeometry CategoryTheory New New.Variety
open scoped Classical MonoidalCategory

variable {k : Type} [Field k] [IsAlgClosed k]
  {A B : Over (Spec (.of k))} [IsAbelianScheme A] [IsAbelianScheme B]
  {ι : Type} {L : LineBundle B.left ι}

lemma Effective.symmetrize {c : Pic A.left} {n : ℕ} (hn : (n : k) ≠ 0)
    (h : Effective (A := A) (c.pull (n • 𝟙 A).left)) :
    Effective (A := A) (c + c.pull (-𝟙 A).left) := by
  obtain ⟨ι,M,rfl⟩ := c.exists_picClass_eq
  have : Module.Finite k ((M.pull (n • 𝟙 A).left).H0 k) := finite_H0 _
  obtain ⟨s,hs,he⟩ := exists_fibre_constant_section_nsmul M n (h.of_picClass rfl)
  obtain ⟨w,hw⟩ := exists_section_of_nsmul (M.mul (M.pull (-𝟙 A).left)) hn s he
  refine ⟨_,_,rfl,w,fun h => hs ?_⟩
  subst w
  exact Subtype.ext (funext fun i => funext fun R => funext fun y => (hw i R y).symm)

/-- The factor 2 is independent of the order of the torsion group and of
its exponent. In particular this implication is uniform as n increases. -/
theorem bounded_factor {M : Pic A.left} (hm : M.ParallelogramLaw)
    (hl : L.picClass.ParallelogramLaw) {t n : ℕ} (hn : (n : k) ≠ 0) (g : A ⟶ B) [IsAdditive g]
    (h : Bounded (A := A) (t • L.picClass.pull ((n • 𝟙 A) ≫ g).left) (n^2 • M)) :
    Bounded (A := A) ((2*t) • L.picClass.pull g.left) (2 • M) := by
  let c := M - t • L.picClass.pull g.left
  have he : Effective (A := A) (c.pull (n • 𝟙 A).left) := by
    rw [show c = _ from rfl,map_sub,map_nsmul,Variety.pull_nsmul_eq_sq_smul hm,
      ← Pic.pull_comp,← Over.comp_left]
    exact h
  have hs : c.pull (-𝟙 A).left = c := by
    dsimp only [c]
    rw [map_sub,map_nsmul,pull_neg hm,Over.id_left,Pic.pull_id,← Pic.pull_comp,
      ← Over.comp_left,AddGrpObj.neg_comp,Category.id_comp,pull_neg hl]
  have he' := he.symmetrize hn
  rw [hs,← two_nsmul] at he'
  unfold Bounded
  rw [← smul_smul,← smul_sub]
  exact he'

/-- An additive map with a sufficiently small quadratic bound is detected
on every prime-to-characteristic division level of the corresponding size. -/
theorem exists_separation [Finite ι] (emb : L.IsProjEmbedding B.hom)
    (hl : L.picClass.ParallelogramLaw) {M : Pic A.left} (hm : M.ParallelogramLaw) :
    ∃ t : ℕ, 0 < t ∧ Separates (A := A) (B := B) M L.picClass t := by
  obtain ⟨κ,N,hN⟩ := (2 • M).exists_picClass_eq
  have := finite_H0 N
  let t := Module.finrank k (N.H0 k) + 1
  refine ⟨t,Nat.succ_pos _,fun n hn f hf hkill h => ?_⟩
  obtain ⟨g,hg,rfl⟩ := exists_additive_factor_of_nsmul hn f hkill
  have h' := bounded_factor hm hl hn g h
  rw [← hN] at h'
  have hz : g = 0 := by
    apply WeakNeron.ProperTorsion.GenericHom.hom_ext_points
    intro x
    rw [AddMonObj.comp_zero,← AddMonObj.zero_comp g (X := 𝟙_ _)]
    by_contra hne
    have hb := succ_le_finrank_of_bounded emb g hne h'
    unfold t at hb
    omega
  rw [hz,AddMonObj.comp_zero]

#print axioms Effective.symmetrize
#print axioms bounded_factor
#print axioms exists_separation
end TorsionFields.Geometry.CMModel
