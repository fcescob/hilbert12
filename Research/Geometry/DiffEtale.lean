import Research.Geometry.DiffEtaleTangent
import Research.Geometry.FirstOrderBase

/-! Differential convergence is invariant along an étale arrow of a finite orbit. -/
noncomputable section
namespace TorsionFields.Geometry.Model
open AlgebraicGeometry CategoryTheory NumberField Filter Hilbert12

variable {K D : Type} [Field K] [NumberField K] [Field D] [Algebra K D]
  {Y : Model K} {U : Y.X.Opens} {P Q : Y.Pt D} {ℓ : Place ℚ} {A : Level K → Id K}

/-- Use the transported basis on the target. The two return monoids may be
different: we compare their matrices only for the same underlying ideal. -/
theorem tangentMatrix_map_of_intertwines {J : Type} [Fintype J] [DecidableEq J]
    (B : Module.Basis J D (Y.TangentSpace P)) (e : Y.TangentSpace P ≃ₗ[D] Y.TangentSpace Q)
    (b : Y.returnSubmonoid P) (c : Y.returnSubmonoid Q)
    (h : ∀ v, e (Y.tangentAction P b v) = Y.tangentAction Q c (e v)) :
    Y.tangentMatrix Q (B.map e) c = Y.tangentMatrix P B b := by
  ext k j
  rw [tangentMatrix_apply, tangentMatrix_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply,
    Module.Basis.map_apply, ← h, Module.Basis.map_repr, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply]

variable [NumberField D]

/-- Eventual fixation at both points allows comparison along the level filter
without extending either representation outside its return monoid. -/
private theorem FirstOrder.transport (h : Y.FirstOrder P ℓ A)
    (hq : ∀ᶠ n in atTop, Y.act (A n) Q = Q) (e : Y.TangentSpace P ≃ₗ[D] Y.TangentSpace Q)
    (he : ∀ (b : Y.returnSubmonoid P) (c : Y.returnSubmonoid Q), b.val = c.val →
      ∀ v, e (Y.tangentAction P b v) = Y.tangentAction Q c (e v)) :
    Y.FirstOrder Q ℓ A := by
  obtain ⟨hp, J, hJ, dJ, B, hB⟩ := h
  refine ⟨hq, J, hJ, dJ, B.map e, fun w => tendsto_iff_forall_eventually_mem.mpr ?_⟩
  intro s hs
  have ht := (tendsto_iff_forall_eventually_mem.mp (hB w)) s hs
  rw [Y.eventually_onReturns_iff] at ht ⊢
  filter_upwards [hp, ht] with n hn hns hqn
  rw [tangentMatrix_map_of_intertwines B e ⟨A n, hn⟩ ⟨A n, hqn⟩ (he _ _ rfl)]
  exact hns hn

theorem GenericEtaleOn.firstOrder_act_iff (he : Y.GenericEtaleOn U) (a : Id K)
    (hP : Y.tangentPoint P ∈ U) (ha : Y.tangentPoint (Y.act a P) ∈ U)
    (hp : ∀ᶠ n in atTop, Y.act (A n) P = P) :
    Y.FirstOrder P ℓ A ↔ Y.FirstOrder (Y.act a P) ℓ A := by
  let e := he.tangentPushEquiv a hP ha
  have hc (b : Y.returnSubmonoid P) (c : Y.returnSubmonoid (Y.act a P)) (hbc : b.val = c.val)
      (v : Y.TangentSpace P) : e (Y.tangentAction P b v) = Y.tangentAction (Y.act a P) c (e v) :=
    Y.tangentPush_action P a b c hbc v
  constructor
  · intro h
    apply h.transport _ e hc
    exact hp.mono fun n hn => (Y.act_comm a (A n) P).trans (congrArg (Y.act a) hn)
  · intro h
    apply h.transport hp e.symm
    intro c b hcb v
    apply e.injective
    rw [LinearEquiv.apply_symm_apply, hc b c hcb.symm, LinearEquiv.apply_symm_apply]

variable [Algebra K ℂ] [IsProper Y.π] {P : Y.Pt ℂ}

/-- On the generic étale open, an ideal operator transports first-order
convergence in both directions. The original point and its image are tested
over one field of definition, not necessarily either minimal point field. -/
theorem GenericEtaleOn.diffId_act_iff (he : Y.GenericEtaleOn U) (a : Id K)
    (hP : Y.tangentPoint P ∈ U) (ha : Y.tangentPoint (Y.act a P) ∈ U) (ho : Y.FiniteOrbit P)
    (hp : ∀ᶠ n in atTop, Y.act (A n) P = P) :
    Y.DiffId P ℓ A ↔ Y.DiffId (Y.act a P) ℓ A := by
  obtain ⟨E, hE, Z, rfl⟩ := Y.defined_of_finiteOrbit ho
  have : NumberField E := NumberField.of_module_finite K E
  rw [← Y.change_act, Y.diffId_change_iff, Y.diffId_change_iff]
  rw [Y.tangentPoint_change] at hP
  rw [← Y.change_act, Y.tangentPoint_change] at ha
  apply he.firstOrder_act_iff a hP ha
  filter_upwards [hp] with n hn
  apply Y.change_injective E.val
  rwa [Y.change_act]

#print axioms tangentMatrix_map_of_intertwines
#print axioms GenericEtaleOn.firstOrder_act_iff
#print axioms GenericEtaleOn.diffId_act_iff
end TorsionFields.Geometry.Model
