import Research.Geometry.CMFormula
import Research.Geometry.CMUnitStabilizer

/-! Stabilizers of the marked torsion on a quotient by the unit maps. -/
noncomputable section
namespace TorsionFields.Geometry.CMModel
open AlgebraicGeometry CategoryTheory NumberField New CMReflex
open scoped MonoidalCategory
set_option maxHeartbeats 1000000

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {B : Row K} [CMType (field B)]
  {L : IntermediateField K ℂ} [NumberField L] [IsGalois K L]
  {G : GoodModel (field B) L L.val.toRingHom} (H : HasFormula B G)
  {X : Scheme.{0}} (q : G.A.left ⟶ X)
  (orbits : ∀ x y : Spec (.of ℂ) ⟶ G.A.left,
    x ≫ q = y ≫ q ↔ ∃ f, UnitMap B G f ∧ x ≫ f = y)
  (γ : Gal(ℂ/K))

include H orbits

/-- On each level a generator over the order suffices. Finiteness of the unit
maps then gives a single witness for all levels, with no bound on their orders. -/
theorem HasFormula.exists_unit_of_marked_stabilizer
    (fixes : ∀ n : ℕ, n ≠ 0 → ∀ P : 𝟙_ _ ⟶ G.X, n • P = 0 →
      specMap γ.toRingHom ≫ P.left ≫ G.q.left ≫ q = P.left ≫ G.q.left ≫ q) :
    ∃ f, UnitMap B G f ∧ ∀ n : ℕ, n ≠ 0 → ∀ P : 𝟙_ _ ⟶ G.X, n • P = 0 →
      P.left ≫ G.q.left ≫ f = specMap γ.toRingHom ≫ P.left ≫ G.q.left := by
  refine finite_choice_levels H.finite (fun f n => ∀ P : 𝟙_ _ ⟶ G.X, n • P = 0 →
    P.left ≫ G.q.left ≫ f = specMap γ.toRingHom ≫ P.left ≫ G.q.left) ?_ ?_
  · rintro f m n _ ⟨c, rfl⟩ h P hP
    exact h P (by rw [mul_comm, mul_smul, hP, smul_zero])
  · intro n hn
    obtain ⟨P, hP, -, gen⟩ := generator_of_free (G.complex_free n (Nat.pos_of_ne_zero hn))
    obtain ⟨f, hf, eq⟩ := (orbits (P.left ≫ G.q.left)
      (specMap γ.toRingHom ≫ P.left ≫ G.q.left)).mp
        (by simpa only [Category.assoc] using (fixes n hn P hP).symm)
    rw [Category.assoc] at eq
    refine ⟨f, hf, fun Q hQ => ?_⟩
    obtain ⟨a, rfl⟩ := gen Q hQ
    obtain ⟨_, _, _, -, act⟩ := hf
    rw [← reassoc_of% G.complexPoint_mulMap a P, G.mulMap_commute act.1,
      reassoc_of% eq, G.complexPoint_mulMap]

/-- A trivial multiplier gives an actual unit map before taking the quotient. -/
theorem HasFormula.marked_stabilizer_of_corrects (hc : Corrects B γ 1) :
    ∀ n : ℕ, n ≠ 0 → ∀ P : 𝟙_ _ ⟶ G.X, n • P = 0 →
      specMap γ.toRingHom ≫ P.left ≫ G.q.left ≫ q = P.left ≫ G.q.left ≫ q := by
  obtain ⟨f, hf⟩ := H.realize γ 1 .one hc
  have unit : UnitMap B G f := ⟨γ, 1, FiniteIdeleGroup.integralSubgroup.one_mem, hc, hf⟩
  intro n hn P hP
  have act := hf.2 n hn P hP
  rw [residueAction_one] at act
  have eq := (orbits (P.left ≫ G.q.left) (specMap γ.toRingHom ≫ P.left ≫ G.q.left)).mpr
    ⟨f, unit, (Category.assoc _ _ _).trans act⟩
  simpa only [Category.assoc] using eq.symm

/-- The stabilizer of the marked torsion on the quotient is exactly the
reciprocity condition with trivial finite multiplier. -/
theorem HasFormula.marked_stabilizer_iff (hB : HalfRow B) :
    (∀ n : ℕ, n ≠ 0 → ∀ P : 𝟙_ _ ⟶ G.X, n • P = 0 →
      specMap γ.toRingHom ≫ P.left ≫ G.q.left ≫ q = P.left ≫ G.q.left ≫ q) ↔
      Corrects B γ 1 := by
  constructor
  · intro fixes
    obtain ⟨_, hf, act⟩ := H.exists_unit_of_marked_stabilizer q orbits γ fixes
    exact H.corrects_one_of_unitMap hB γ hf act
  · exact H.marked_stabilizer_of_corrects q orbits γ

#print axioms HasFormula.exists_unit_of_marked_stabilizer
#print axioms HasFormula.marked_stabilizer_of_corrects
#print axioms HasFormula.marked_stabilizer_iff
end TorsionFields.Geometry.CMModel
