import Research.Geometry.JetFrameSeries

/-! Read a generic formal velocity on the original stalk by first pulling
back to the geometric fiber. The coordinate readings are a linear basis
when the variables come from generators of the section ideal. -/
noncomputable section
namespace TorsionFields.Geometry.Model
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing TrivSqZeroExt
open ReturnComparison Disk TangentMatrix Rigidity.Chart
open scoped Classical Matrix

variable {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F]
  (Y : Model K) (Z : Y.Pt F)

abbrev JetGerm : Type := (Y.geometricFiber F).presheaf.stalk (Y.geometricPoint Z)

local notation "q" => pullback.fst Y.π (genericMap K F)
local notation "π₀" => pullback.snd Y.π (genericMap K F)
local notation "x₀" => Y.geometricPoint Z
local notation "s₀" => Y.geometricSection Z
local notation "S₀" => Y.geometricFiber F
local notation "b₀" => stalkBase π₀ x₀
local notation "ε₀" => sectionEval s₀ x₀ rfl
local notation "j₀" => algebraMap (Y.JetGerm Z) (AdicCompletion (maximalIdeal (Y.JetGerm Z)) (Y.JetGerm Z))

variable {J : Type} [Fintype J] (C : Y.JetChart Z J)

def jetTaylor : Y.JetGerm Z →+* MvPowerSeries J F := C.ringEquiv.toRingHom.comp j₀

omit [Fintype J] in
lemma jetTaylor_constant (r : Y.JetGerm Z) :
    MvPowerSeries.constantCoeff (Y.jetTaylor Z C r) = ε₀ r := by
  have h : Y.jetTaylor Z C r - MvPowerSeries.C (ε₀ r) ∈ maximalIdeal (MvPowerSeries J F) := by
    have := LocallyOfFiniteType.isLocallyNoetherian π₀
    have h₀ : r - b₀ (ε₀ r) ∈ maximalIdeal (Y.JetGerm Z) := by
      rw [mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      have he := hu.map ε₀
      rw [map_sub, show ε₀ (b₀ (ε₀ r)) = ε₀ r from
        sectionEval_stalkBase (Y.jetSection_base Z) rfl _, sub_self] at he
      exact not_isUnit_zero he
    have hm := Ideal.mem_map_of_mem C.ringEquiv.toRingHom
      (map_maximalIdeal_le j₀ (Ideal.mem_map_of_mem j₀ h₀))
    rw [map_maximalIdeal_of_surjective _ C.ringEquiv.surjective] at hm
    change C.ringEquiv (j₀ (r - b₀ (ε₀ r))) ∈ _ at hm
    rw [map_sub, map_sub, C.apply_base] at hm
    exact hm
  rw [mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff,
    map_sub, MvPowerSeries.constantCoeff_C, isUnit_iff_ne_zero, not_ne_iff, sub_eq_zero] at h
  exact h

/-- Dual-valued first jet on the geometric fiber stalk. -/
def jetReading (x : J → F) : Y.JetGerm Z →+* DualNumber F :=
  (ChartTangent.jet (RingHom.id F) x).comp (Y.jetTaylor Z C)

lemma jetReading_base (x : J → F) : (Y.jetReading Z C x).comp b₀ = Dual.base F := by
  apply RingHom.ext
  intro a
  change ChartTangent.jet (RingHom.id F) x (C.ringEquiv (j₀ (b₀ a))) = _
  rw [C.apply_base, ChartTangent.jet_base]
  rfl

lemma jetReading_reduce (x : J → F) : (Dual.reduce F).comp (Y.jetReading Z C x) = ε₀ :=
  RingHom.ext (Y.jetTaylor_constant Z C)

lemma jetReading_loop (a : Y.returnSubmonoid Z) (x : J → F) :
    (Y.jetReading Z C x).comp (loop (Y.geometricEnd F a.val) x₀ (Y.jetPoint_fixed Z a)) =
      Y.jetReading Z C (jacobian (Y.jetSeries Z C a) *ᵥ x) := by
  have ht (r : Y.JetGerm Z) :
      Y.jetTaylor Z C (loop (Y.geometricEnd F a.val) x₀ (Y.jetPoint_fixed Z a) r) =
        (Y.jetTaylor Z C r).subst (Y.jetSeries Z C a) := by
    rw [← Y.jetSeries_subst, Chart.coordEnd_apply]
    change _ = C.ringEquiv (Disk.map _ (C.ringEquiv.symm (C.ringEquiv (j₀ r))))
    rw [RingEquiv.symm_apply_apply, Disk.map_algebraMap]
    rfl
  apply RingHom.ext
  intro r
  rw [RingHom.comp_apply, jetReading, RingHom.comp_apply, ht,
    ChartTangent.jet_subst _ (Y.jetSeries_constant Z C a)]
  rfl

/-- The pullback on stalks, with the point identification made explicit. -/
def jetPull : Y.X.presheaf.stalk (Y.tangentPoint Z) →+* Y.JetGerm Z :=
  ((q).stalkMap x₀).hom.comp (Y.X.presheaf.stalkSpecializes (specializes_of_eq (Y.jetPoint_fst Z))).hom

lemma sp_jetPull : sp (Y.jetPull Z) ≫ Y.X.fromSpecStalk (Y.tangentPoint Z) =
    (S₀).fromSpecStalk x₀ ≫ q := by
  rw [jetPull, sp_comp, Category.assoc]
  simp only [sp, CommRingCat.ofHom_hom, Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
    Scheme.SpecMap_stalkMap_fromSpecStalk]

def jetLift (x : J → F) : Spec (.of (DualNumber F)) ⟶ S₀ :=
  sp (Y.jetReading Z C x) ≫ (S₀).fromSpecStalk x₀

lemma jetLift_base (x : J → F) : Y.jetLift Z C x ≫ π₀ = sp (Dual.base F) := by
  rw [jetLift, Category.assoc, ← sp_stalkBase, ← sp_comp, jetReading_base]

private lemma reading_reduce (x : J → F) :
    (Dual.reduce F).comp ((Y.jetReading Z C x).comp (Y.jetPull Z)) = Y.tangentEval Z := by
  rw [← RingHom.comp_assoc, jetReading_reduce]
  apply sp_inj
  rw [← cancel_mono (Y.X.fromSpecStalk (Y.tangentPoint Z)), sp_comp, Category.assoc,
    sp_jetPull, ← Category.assoc, show sp ε₀ ≫ (S₀).fromSpecStalk x₀ = s₀ from sp_sectionEval rfl,
    jetSection_fst, sp_tangentEval]

private lemma reading_base (x : J → F) :
    ((Y.jetReading Z C x).comp (Y.jetPull Z)).comp (stalkBase Y.π (Y.tangentPoint Z)) =
      (Dual.base F).comp ((Y.tangentEval Z).comp (stalkBase Y.π (Y.tangentPoint Z))) := by
  apply sp_inj
  rw [sp_comp, sp_comp, sp_comp, sp_comp, sp_stalkBase, Category.assoc,
    ← Category.assoc (sp (Y.jetPull Z)), sp_jetPull, Category.assoc, pullback.condition,
    ← Category.assoc ((S₀).fromSpecStalk x₀), ← Category.assoc, ← Category.assoc,
    show (sp (Y.jetReading Z C x) ≫ _) ≫ π₀ = _ from Y.jetLift_base Z C x,
    ← Category.assoc (sp (Y.tangentEval Z)), sp_tangentEval, Z.property]

/-- The differential of a formal chart in geometric direction. -/
def jetVelocity : (J → F) →ₗ[F] Y.TangentSpace Z where
  toFun x := ofDual _ (Y.reading_reduce Z C x) (Y.reading_base Z C x)
  map_add' x y := Subtype.ext (funext fun r =>
    map_add (ChartTangent.linear (RingHom.id F) (Y.jetTaylor Z C (Y.jetPull Z r))) x y)
  map_smul' c x := Subtype.ext (funext fun r =>
    map_smul (ChartTangent.linear (RingHom.id F) (Y.jetTaylor Z C (Y.jetPull Z r))) c x)

lemma jetVelocity_map (x : J → F) :
    (Y.tangentVector Z (Y.jetVelocity Z C x)).map = Y.jetLift Z C x ≫ q := by
  simp only [tangentVector, jetVelocity, LinearMap.coe_mk, AddHom.coe_mk, dualHom_ofDual,
    sp_comp, Category.assoc, sp_jetPull, jetLift]

lemma jetVelocity_action (a : Y.returnSubmonoid Z) (x : J → F) :
    Y.jetVelocity Z C (jacobian (Y.jetSeries Z C a) *ᵥ x) =
      Y.tangentAction Z a (Y.jetVelocity Z C x) := by
  apply Y.tangentVector_map_injective Z
  dsimp only
  rw [jetVelocity_map, tangentVector_action, jetVelocity_map, jetLift, ← jetReading_loop, sp_comp]
  simp only [jetLift, Category.assoc, loop_fromSpecStalk_assoc, geometricEnd, Y.baseEnd_fst]

variable (r : J → Y.JetGerm Z)
  (hr : RingHom.ker (sectionEval (Y.geometricSection Z) (Y.geometricPoint Z) rfl) =
    Ideal.span (Set.range r))
  (hx : ∀ i, Y.jetTaylor Z C (r i) = MvPowerSeries.X i)

include hx in
lemma jetReading_parameter (x : J → F) (i : J) : (Y.jetReading Z C x (r i)).snd = x i := by
  rw [jetReading, RingHom.comp_apply, hx, ChartTangent.jet_snd,
    ChartTangent.linear_matrix (RingHom.id F) x MvPowerSeries.X i, jacobian_X,
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]

include hx in
lemma jetVelocity_injective : Function.Injective (Y.jetVelocity Z C) := by
  intro x y he
  have h : Y.jetLift Z C x = Y.jetLift Z C y := by
    apply pullback.hom_ext
    · rw [← jetVelocity_map, ← jetVelocity_map, he]
    · rw [jetLift_base, jetLift_base]
  have heq : Y.jetReading Z C x = Y.jetReading Z C y :=
    sp_inj ((cancel_mono ((S₀).fromSpecStalk x₀)).mp h)
  funext i
  rw [← Y.jetReading_parameter Z C r hx x i, ← Y.jetReading_parameter Z C r hx y i, heq]

include hr hx in
lemma jetVelocity_surjective : Function.Surjective (Y.jetVelocity Z C) := by
  intro w
  have he : sp (algebraMap F F) ≫ s₀ ≫ q = sp (RingHom.id F) ≫ Z.val := by
    rw [Y.jetSection_fst]
  obtain ⟨T, hT, ho, ht⟩ := (Y.tangentVector Z w).exists_pullback_tangent (RingHom.id F)
    (Y.jetSection_base Z) he
  let t := Disk.tangentEval ht (y := x₀) rfl
  let x (i : J) := (t (r i)).snd
  have hv : Y.jetReading Z C x = t := by
    refine ChartTangent.ext_on_parameters b₀ ε₀ (RingHom.id F)
      (sectionEval_stalkBase (Y.jetSection_base Z) rfl) r hr (Y.jetReading_reduce Z C x)
      (Disk.tangentEval_reduce ht rfl) ?_ (Y.jetReading_parameter Z C r hx x)
    exact (Y.jetReading_base Z C x).trans (Disk.tangentEval_stalkBase ht rfl ho).symm
  refine ⟨x, Y.tangentVector_map_injective Z ?_⟩
  dsimp only
  rw [jetVelocity_map, jetLift, hv, show sp t ≫ (S₀).fromSpecStalk x₀ = T from
    Disk.sp_tangentEval ht rfl, hT, Vector.extendMap, Dual.change_id,
    sp, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]

/-- The chart maps its velocity columns bijectively to the geometric tangent space. -/
def jetVelocityEquiv : (J → F) ≃ₗ[F] Y.TangentSpace Z :=
  LinearEquiv.ofBijective (Y.jetVelocity Z C) ⟨Y.jetVelocity_injective Z C r hx,
    Y.jetVelocity_surjective Z C r hr hx⟩

#print axioms jetVelocity_action
#print axioms jetVelocityEquiv
end TorsionFields.Geometry.Model
