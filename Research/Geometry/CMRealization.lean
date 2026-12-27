import Research.Geometry.CMOperators
import Research.Geometry.CMMarkedStabilizer
import Research.Geometry.CMQuotientTorsion
import Research.Geometry.Realization

/-! From a single marked fibre to the entire proper quotient and all of
its periodic points, including the images of the non-distinguished fibres. -/
noncomputable section
namespace TorsionFields.Geometry
open AlgebraicGeometry CategoryTheory NumberField IntermediateField
open scoped Classical MonoidalCategory Pointwise
set_option maxHeartbeats 1500000

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]

theorem Model.fixes_finiteField_iff (Y : Model K) [IsProper Y.π] (γ : Gal(ℂ/K)) :
    Fixes (γ.restrictNormal (KAb K)) Y.finiteField ↔
      ∀ P : Y.Pt ℂ, Y.FiniteOrbit P → Y.change γ.toAlgHom P = P := by
  constructor
  · intro h P ho
    apply (Y.change_eq_iff γ P).mpr
    intro z hz
    have hz' := (Y.fieldOf_le_iff Y.FiniteOrbit _).mp le_rfl P (Y.defined_of_finiteOrbit ho) ho hz
    let a : KAb K := ⟨z,Y.finiteField_le_KAb hz'⟩
    exact (AlgEquiv.restrictNormal_apply (KAb K) γ a).symm.trans
      (congrArg Subtype.val (h a hz'))
  · intro h
    have he : Y.finiteField ≤ FixedBy.intermediateField K ℂ γ := by
      refine (Y.fieldOf_le_iff _ _).mpr fun P _ hp z hz => ?_
      exact (Y.change_eq_iff γ P).mp (h P hp) z hz
    exact fun a ha => Subtype.ext ((AlgEquiv.restrictNormal_apply (KAb K) γ a).trans (he ha))

namespace CMModel.HasFormula
open New CMReflex
variable {B : Row K} [CMType (field B)] {L : IntermediateField K ℂ} [NumberField L]
  [IsGalois K L] {G : GoodModel (field B) L L.val.toRingHom} (H : HasFormula B G)

abbrev point (P : 𝟙_ _ ⟶ G.X) : H.model.Pt ℂ :=
  G.quotientPoint H.model H.proj H.proj_structureMap P

lemma finite_point_iff (P : 𝟙_ _ ⟶ G.X) :
    H.model.FiniteOrbit (H.point P) ↔ ∃ n : ℕ, n ≠ 0 ∧ n • P = 0 := by
  have : IsFinite (show G.A.left ⟶ H.model.X from H.proj) := H.proj_finite
  apply G.finiteOrbit_quotientPoint_iff (B := B) H.model H.proj H.proj_structureMap H.proj_eq_iff
  exact fun a => ⟨H.operator a,_,_,_,H.operator_acts a,H.operator_proj a⟩

/-- Even a complex point on a different arithmetic sheet is an ideal
translate of a marked torsion point whenever its orbit is finite. -/
theorem finite_point_translate (Q : H.model.Pt ℂ) (hQ : H.model.FiniteOrbit Q) :
    ∃ (P : 𝟙_ _ ⟶ G.X) (n : ℕ) (a : Id K), n ≠ 0 ∧ n • P = 0 ∧ Q = H.model.act a (H.point P) := by
  obtain ⟨R,hR,he⟩ := exists_lift_projection H.cover G.spaceMap H.group_over Q.val
  obtain ⟨γ,P,rfl⟩ := G.exists_spacePoint R (he.trans Q.property)
  have heq : H.model.change γ.toAlgHom (H.point P) = Q := by
    apply Subtype.ext
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (New.specMap γ.toRingHom ≫ ·) (Category.assoc P.left G.q.left H.proj).symm).trans
        ((Category.assoc _ _ _).symm.trans hR))
  rw [← heq] at hQ
  have h := (H.model.finite_orbit_change γ.toAlgHom (H.point P)).mp hQ
  obtain ⟨n,hn,hp⟩ := (H.finite_point_iff P).mp h
  obtain ⟨a,ha⟩ := (H.model.finiteOrbit_action _ (H.model.defined_of_finiteOrbit h) h).1 γ
  exact ⟨P,n,a,hn,hp,heq.symm.trans ha⟩

theorem fixes_iff (hB : HalfRow B) (γ : Gal(ℂ/K)) :
    Fixes (γ.restrictNormal (KAb K)) H.model.finiteField ↔ Corrects B γ 1 := by
  rw [H.model.fixes_finiteField_iff,← H.marked_stabilizer_iff H.proj H.proj_eq_iff γ hB]
  constructor
  · intro fix n hn P hp
    exact congrArg Subtype.val (fix (H.point P) ((H.finite_point_iff P).mpr ⟨n,hn,hp⟩))
  · intro fix Q hQ
    obtain ⟨P,n,a,hn,hp,rfl⟩ := H.finite_point_translate Q hQ
    rw [H.model.change_act]
    exact congrArg (H.model.act a) (Subtype.ext (fix n hn P hp))

/-- Exact equality, not just finite index or agreement after rationalizing
the character lattice. -/
theorem periodicField (hB : HalfRow B) : H.model.periodicField = rowField B := by
  have h (u : IdeleGroup K) : Fixes (recK K u) H.model.finiteField ↔ Fixes (recK K u) (rowField B) := by
    obtain ⟨γ,hγ⟩ := complex_restrict_surjective (KAb K) (recK K u)
    have he : γ.restrictNormal (KAb K) = recK K u := hγ
    exact (he ▸ H.fixes_iff hB γ : Fixes (recK K u) H.model.finiteField ↔ Corrects B γ 1).trans
      ((corrects_one_iff_mem_diagonal hB he.symm).trans (recK_fixes_rowField_iff (.inr hB) u).symm)
  rw [H.model.periodicField_eq_finiteField]
  exact le_antisymm ((le_iff_recK_fixes H.model.finiteField_le_KAb (rowField_le_KAb _)).mpr
    fun u => (h u).mpr) ((le_iff_recK_fixes (rowField_le_KAb _) H.model.finiteField_le_KAb).mpr
    fun u => (h u).mp)

end CMModel.HasFormula

open CMModel CMReflex

/-- The order on the reflex field and the group quotient realize the
specified row in dimension precisely half its orbit size. -/
theorem HalfRow.proper_model {B : Row K} (hB : HalfRow B) :
    ∃ Y : Model K, IsProper Y.π ∧ 1 ≤ Y.dim ∧
      Y.dim = ↑((MulAction.orbit Aut B).ncard / 2) ∧ Y.periodicField = rowField B := by
  let := CMReflex.isCMField hB
  let := cmTypeOfHalfRow (typeRow_halfRow B hB)
  obtain ⟨T,_,_,G,H⟩ := exists_formula hB
  refine ⟨H.model,H.proper_model,?_,?_,H.periodicField hB⟩
  · rw [H.dim]
    exact_mod_cast Fintype.card_pos (α := InfinitePlace (field B))
  · have he : (MulAction.orbit Aut B).ncard = 2 * Fintype.card (InfinitePlace (field B)) := by
      rw [← finrank_field,← InfinitePlace.card_add_two_mul_card_eq_rank,
        IsTotallyComplex.nrRealPlaces_eq_zero,zero_add]
      simp [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
    rw [H.dim,he,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

theorem Classified.realizes {d : ℕ} {F : IntermediateField K ℂ} (h : Classified d F) (hd : 0 < d) :
    Realizes d F := by
  apply h.realizes_of_rows hd
  intro B hB hb
  obtain ⟨Y,hY,hpos,he,hf⟩ := hB.proper_model
  refine ⟨Y,hY,hpos,?_,hf⟩
  rw [he]
  have : (MulAction.orbit Aut B).ncard / 2 ≤ d := by omega
  exact_mod_cast this

#print axioms CMModel.HasFormula.periodicField
#print axioms HalfRow.proper_model
#print axioms Classified.realizes
end TorsionFields.Geometry
