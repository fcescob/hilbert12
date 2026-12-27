import Research.Geometry.TangentMatrix

/-! Change of coefficient field on the entire tangent representation, not
just on its rational eigenlines. -/
noncomputable section
namespace TorsionFields.Geometry
open AlgebraicGeometry CategoryTheory IsLocalRing TrivSqZeroExt TensorProduct
open ReturnComparison Disk TangentMatrix
open scoped Classical

variable {K D : Type} [Field K] [NumberField K] [Field D]

section
variable {E : Type} [Field E]

private lemma mul_on_submonoid {M : Type} [Monoid M] {S : Submonoid M} (χ : S →* Eˣ)
    {a b : M} (ha : a ∈ S) (hb : b ∈ S) :
    χ ⟨a * b, S.mul_mem ha hb⟩ = χ ⟨a, ha⟩ * χ ⟨b, hb⟩ :=
  map_mul χ (⟨a, ha⟩ : S) ⟨b, hb⟩

/-- Turn a monoid eigencharacter on return ideals into the character used
by the geometric and arithmetic comparisons. -/
def IdealCharacter.ofSubmonoid {S : Submonoid (Id K)} (χ : S →* Eˣ) : IdealCharacter K E where
  domain := S
  value a := if h : a ∈ S then χ ⟨a, h⟩ else 1
  mul a ha b hb := by
    simp only [dite_eq_left (S.mul_mem ha hb), dite_eq_left ha, dite_eq_left hb]
    exact mul_on_submonoid χ ha hb

@[simp] lemma IdealCharacter.ofSubmonoid_apply {S : Submonoid (Id K)} (χ : S →* Eˣ)
    (a : Id K) (ha : a ∈ S) : (IdealCharacter.ofSubmonoid χ).value a = χ ⟨a, ha⟩ :=
  dite_eq_left ha

end

namespace Model
variable [Algebra K D] (Y : Model K) (P : Y.Pt D)

theorem vector_of_return_character (χ : Y.returnSubmonoid P →* Dˣ)
    {v : Y.TangentSpace P} (hv : v ≠ 0)
    (he : ∀ a, Y.tangentAction P a v = (χ a).val • v) :
    (Y.tangentVector P v).Nonzero ∧ (Y.tangentVector P v).Eigen (IdealCharacter.ofSubmonoid χ) := by
  refine Y.vector_of_eigen P le_rfl hv ?_
  intro a ha
  rw [IdealCharacter.ofSubmonoid_apply χ a ha]
  exact he _

private lemma eval_unique (p : Y.X.presheaf.stalk (Y.tangentPoint P) →+* D)
    (hp : sp p ≫ Y.X.fromSpecStalk (Y.tangentPoint P) = P.val) : p = Y.tangentEval P := by
  apply sp_inj
  rw [← cancel_mono (Y.X.fromSpecStalk (Y.tangentPoint P)), hp, Y.sp_tangentEval]

/-- Transport along an identification of the point and the evaluation on
its stalk. The formula on dual-number maps avoids dependent casts later. -/
private def tangentTransport {y : Y.X} (p : Y.X.presheaf.stalk y →+* D)
    (hy : Y.tangentPoint P = y) (hp : sp p ≫ Y.X.fromSpecStalk y = P.val) :
    Space (stalkBase Y.π y) p ≃ₗ[D] Y.TangentSpace P := by
  subst y
  obtain rfl := Y.eval_unique P p hp
  exact .refl _ _

private lemma tangentTransport_map {y : Y.X} (p : Y.X.presheaf.stalk y →+* D)
    (hy : Y.tangentPoint P = y) (hp : sp p ≫ Y.X.fromSpecStalk y = P.val)
    (v : Space (stalkBase Y.π y) p) :
    (Y.tangentVector P (Y.tangentTransport P p hy hp v)).map = sp (dualHom v) ≫ Y.X.fromSpecStalk y := by
  subst y
  obtain rfl := Y.eval_unique P p hp
  rfl

variable {E : Type} [Field E] [Algebra K E]

lemma tangentPoint_change (i : D →ₐ[K] E) :
    Y.tangentPoint (Y.change i P) = Y.tangentPoint P :=
  congrArg P.val (show sp i.toRingHom (closedPoint E) = closedPoint D from
    comap_closedPoint i.toRingHom)

lemma returnSubmonoid_change (i : D →ₐ[K] E) : Y.returnSubmonoid (Y.change i P) =
    Y.returnSubmonoid P := by
  ext a
  rw [mem_returnSubmonoid, mem_returnSubmonoid, ← Y.change_act, (Y.change_injective i).eq_iff]

/-- View the same return as an ideal fixing the changed point. -/
def changeReturn (i : D →ₐ[K] E) : Y.returnSubmonoid P →* Y.returnSubmonoid (Y.change i P) :=
  Submonoid.inclusion (Y.returnSubmonoid_change P i).ge

variable (E) [Algebra D E] [IsScalarTower K D E]
local notation "ι" => IsScalarTower.toAlgHom K D E
local notation "Q" => Y.change ι P

private lemma change_eval : sp ((algebraMap D E).comp (Y.tangentEval P)) ≫
    Y.X.fromSpecStalk (Y.tangentPoint P) = (Q).val := by
  rw [sp_comp, Category.assoc, Y.sp_tangentEval]
  rfl

private def tangentStalkChange : E ⊗[D] Y.TangentSpace P ≃ₗ[E]
    Space (stalkBase Y.π (Y.tangentPoint P)) ((algebraMap D E).comp (Y.tangentEval P)) := by
  haveI := finite_stalk Y.π (Y.tangentPoint P) ((algebraMap D E).comp (Y.tangentEval P))
  have h := finrank_stalk_change Y.π (Y.tangentPoint P) (Y.tangentEval P) E
  refine LinearEquiv.ofBijective (baseChange E _ _) ⟨baseChange_injective E _ _, ?_⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Module.finrank_baseChange.trans h.symm)).mp (baseChange_injective E _ _)

/-- All tangent vectors over `E` are obtained by scalar extension from `D`. -/
def tangentBaseChange : E ⊗[D] Y.TangentSpace P ≃ₗ[E] Y.TangentSpace Q :=
  (Y.tangentStalkChange P E).trans (Y.tangentTransport Q _ (Y.tangentPoint_change P ι)
    (Y.change_eval P E))

lemma tangentBaseChange_tmul (c : E) (v : Y.TangentSpace P) :
    (Y.tangentVector Q (Y.tangentBaseChange P E (c ⊗ₜ[D] v))).map =
      sp (Dual.change (algebraMap D E) c) ≫ (Y.tangentVector P v).map := by
  rw [tangentBaseChange, LinearEquiv.trans_apply, tangentTransport_map]
  have he : dualHom (Y.tangentStalkChange P E (c ⊗ₜ[D] v)) =
      (Dual.change (algebraMap D E) c).comp (dualHom v) := by
    apply RingHom.ext
    intro x
    apply TrivSqZeroExt.ext
    · rw [RingHom.comp_apply, Dual.change_fst]; rfl
    · rw [RingHom.comp_apply, Dual.change_snd]; rfl
  rw [he, sp_comp, Category.assoc]
  rfl

lemma tangentBaseChange_one (v : Y.TangentSpace P) :
    Y.tangentVector Q (Y.tangentBaseChange P E (1 ⊗ₜ[D] v)) = (Y.tangentVector P v).extend ι :=
  Vector.map_injective Y Q (Y.tangentBaseChange_tmul P E 1 v)

/-- The extension is an intertwiner for the whole return monoid. -/
theorem tangentBaseChange_action (a : Y.returnSubmonoid P) (v : E ⊗[D] Y.TangentSpace P) :
    Y.tangentBaseChange P E ((Y.tangentAction P a).baseChange E v) =
      Y.tangentAction Q (Y.changeReturn P ι a) (Y.tangentBaseChange P E v) := by
  induction v using TensorProduct.inductionOn with
  | tmul c w =>
    apply Y.tangentVector_map_injective Q
    dsimp only
    rw [LinearMap.baseChange_tmul, tangentVector_action, tangentBaseChange_tmul,
      tangentBaseChange_tmul, tangentVector_action, Category.assoc]
    rfl
  | add v w hv hw => rw [map_add, map_add, map_add, map_add, hv, hw]

/-- The eigencharacter is allowed to be defined only over `E`. -/
theorem vector_of_baseChange_eigen (χ : Y.returnSubmonoid P →* Eˣ)
    {v : E ⊗[D] Y.TangentSpace P} (hv : v ≠ 0)
    (he : ∀ a, (Y.tangentAction P a).baseChange E v = (χ a).val • v) :
    (Y.tangentVector Q (Y.tangentBaseChange P E v)).Nonzero ∧
      (Y.tangentVector Q (Y.tangentBaseChange P E v)).Eigen (IdealCharacter.ofSubmonoid χ) := by
  refine Y.vector_of_eigen Q (Y.returnSubmonoid_change P ι).ge
    ((Y.tangentBaseChange P E).map_ne_zero_iff.mpr hv) ?_
  intro a ha
  rw [IdealCharacter.ofSubmonoid_apply χ a ha]
  exact (Y.tangentBaseChange_action P E ⟨a, ha⟩ v).symm.trans
    ((congrArg (Y.tangentBaseChange P E) (he ⟨a, ha⟩)).trans (map_smul _ _ _))

end Model

#print axioms Model.vector_of_return_character
#print axioms Model.returnSubmonoid_change
#print axioms Model.tangentBaseChange
#print axioms Model.tangentBaseChange_one
#print axioms Model.tangentBaseChange_action
#print axioms Model.vector_of_baseChange_eigen
end TorsionFields.Geometry
