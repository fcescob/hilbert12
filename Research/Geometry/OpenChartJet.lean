import Research.Geometry.OpenChart
import Research.Geometry.ChartTangentSeries

/-! First-order points of an ordinary open chart over a coefficient field.
Only the Cartesian square is needed to retain velocities after projection;
there is no dimension or properness assumption. -/
noncomputable section
namespace TorsionFields.Geometry.Model.OpenChart
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
open ReturnComparison Disk TangentMatrix Rigidity.Chart ChartTangent
open scoped Classical Matrix

variable {K O J F : Type} [Field K] [NumberField K] {Y : Model K}
  [CommRing O] [Fintype J] [Field F]

/-- Dual-number points obtained by evaluating one formal point depend linearly
on the parameters. It suffices to test germs at the closed image. -/
private lemma linear_jet [IsLocalRing O] [Algebra K F] (i : O →+* F) (Q : Y.Pt F)
    (t : Spec (.of (MvPowerSeries J O)) ⟶ Y.X)
    (hQ : Q.val = sp i ≫ sp MvPowerSeries.constantCoeff ≫ t)
    (ho : ∀ x : J → F, (sp (jet i x) ≫ t) ≫ Y.π = sp (Dual.base F) ≫ genericMap K F) :
    ∃ u : (J → F) →ₗ[F] Y.TangentSpace Q,
      ∀ x, (Y.tangentVector Q (u x)).map = sp (jet i x) ≫ t := by
  let V (x : J → F) : Y.Vector Q := {
    map := sp (jet i x) ≫ t
    atPoint := by
      rw [← Category.assoc, ← sp_comp, hQ, ← Category.assoc, ← sp_comp]
      rfl
    «over» := ho x }
  let u (x) := (Y.tangentEquiv Q).symm (V x)
  have hu (x) : (Y.tangentVector Q (u x)).map = sp (jet i x) ≫ t :=
    congrArg Vector.map ((Y.tangentEquiv Q).apply_symm_apply (V x))
  let y := t (closedPoint (MvPowerSeries J O))
  have h : Y.tangentPoint Q ⤳ y := by
    change Q.val (closedPoint F) ⤳ y
    rw [hQ]
    exact (specializes_closedPoint _).map t.continuous
  let s := (Y.X.presheaf.stalkSpecializes h).hom
  have hs : sp s ≫ Y.X.fromSpecStalk y = Y.X.fromSpecStalk (Y.tangentPoint Q) :=
    Scheme.SpecMap_stalkSpecializes_fromSpecStalk h
  have ext {a b : Y.TangentSpace Q} (he : ∀ r, a.val (s r) = b.val (s r)) : a = b := by
    have he' : (dualHom a).comp s = (dualHom b).comp s :=
      RingHom.ext fun r => TrivSqZeroExt.ext rfl (he r)
    apply Y.tangentVector_map_injective Q
    dsimp only [tangentVector]
    rw [← hs, ← Category.assoc, ← Category.assoc, ← sp_comp, ← sp_comp, he']
  have hr (x : J → F) (r) : (u x).val (s r) =
      ChartTangent.linear i (sectionEval t y rfl r) x := by
    have he : (dualHom (u x)).comp s = (jet i x).comp (sectionEval t y rfl) := by
      apply sp_inj
      rw [← cancel_mono (Y.X.fromSpecStalk y), sp_comp, sp_comp, Category.assoc,
        Category.assoc, hs, sp_sectionEval]
      exact hu x
    exact congrArg TrivSqZeroExt.snd (RingHom.congr_fun he r)
  refine ⟨⟨⟨u, fun x y => ext (fun r => ?_)⟩, fun c x => ext (fun r => ?_)⟩, hu⟩
  · rw [hr, map_add, ← hr, ← hr]
    rfl
  · rw [hr, map_smul, ← hr]
    rfl

variable {v : Place K} {p : ℕ} [Fact p.Prime] [IsDomain O] [IsDiscreteValuationRing O]
  [CharZero O] [IsAdicComplete (maximalIdeal O) O] (C : Y.OpenChart v p O J) (i : O →+* F)

/-- Evaluate the chart on a first-order velocity, keeping the base constant. -/
def jetPoint (x : J → F) : Spec (.of (DualNumber F)) ⟶ C.X :=
  sp (jet i x) ≫ C.chart.formalPoint

lemma jetPoint_base (x : J → F) : C.jetPoint i x ≫ C.π = sp (Dual.base F) ≫ sp i := by
  rw [jetPoint, Category.assoc, Chart.formalPoint_over, ← sp_comp, ← sp_comp]
  exact congrArg sp (RingHom.ext (jet_base i x))

variable [DecidableEq J]

lemma jetPoint_action (a : C.returning) (x : J → F) :
    C.jetPoint i ((C.linear a).map i *ᵥ x) = C.jetPoint i x ≫ C.u a.val := by
  have he : (jet i x).comp (C.endo a).toRingHom = jet i ((C.linear a).map i *ᵥ x) := by
    apply RingHom.ext
    intro r
    change jet i x (C.endo a r) = _
    rw [C.subst_eq, jet_subst i (C.constant a)]
    rfl
  rw [jetPoint, ← he, sp_comp, Category.assoc, jetPoint, Category.assoc,
    C.chart.formalPoint_comp (C.uπ _) (C.closed_fixed a)]
  rfl

/-- Unimodular tests in the original stalk separate all first jets. -/
lemma jetPoint_injective : Function.Injective (C.jetPoint i) := by
  let A := C.X.presheaf.stalk C.y
  let j := algebraMap A (AdicCompletion (maximalIdeal A) A)
  obtain ⟨r, hr⟩ := exists_unimodular_tests C.chart.ringEquiv
  have h : IsUnit ((jacobian fun k => C.chart.ringEquiv (j (r k))).map i) := hr.map i.mapMatrix
  intro x y he
  have he' : (jet i x).comp (C.chart.ringEquiv.toRingHom.comp j) =
      (jet i y).comp (C.chart.ringEquiv.toRingHom.comp j) := by
    apply sp_inj
    rw [← cancel_mono (C.X.fromSpecStalk C.y), sp_comp _ (jet i x), sp_comp _ (jet i y),
      Category.assoc, Category.assoc]
    exact he
  apply Matrix.mulVec_injective_of_isUnit h
  funext k
  exact congrArg TrivSqZeroExt.snd (RingHom.congr_fun he' (r k))

/-- The integral Jacobians give a subrepresentation of the actual tangent
action after any coefficient map identifying the base point. -/
theorem exists_jetTangent [Algebra K F] (Q : Y.Pt F) (hQ : Q.val = sp i ≫ C.root) :
    ∃ u : (J → F) →ₗ[F] Y.TangentSpace Q, Function.Injective u ∧
      ∀ a : C.returning, ∀ h : Y.act a.val Q = Q, ∀ x : J → F,
        u ((C.linear a).map i *ᵥ x) = Y.tangentAction Q ⟨a.val, h⟩ (u x) := by
  have h0 : Q.val = sp i ≫ sp MvPowerSeries.constantCoeff ≫ C.chart.formalPoint ≫ C.q := by
    rw [← Category.assoc _ C.chart.formalPoint C.q,
      C.chart.constantCoeff_formalPoint C.section_eq rfl C.origin, hQ]
  have ho (x : J → F) : (sp (jet i x) ≫ C.chart.formalPoint ≫ C.q) ≫ Y.π =
      sp (Dual.base F) ≫ genericMap K F := by
    rw [← Category.assoc, Category.assoc, C.pb.w, ← Category.assoc,
      show (sp (jet i x) ≫ _) ≫ C.π = _ from C.jetPoint_base i x,
      Category.assoc, ← Q.property, hQ, Category.assoc, C.root_over]
  obtain ⟨u, hu⟩ := linear_jet i Q _ h0 ho
  have hm (x) : (Y.tangentVector Q (u x)).map = C.jetPoint i x ≫ C.q :=
    (hu x).trans (Category.assoc ..).symm
  refine ⟨u, ?_, fun a h x => ?_⟩
  · intro x y he
    apply C.jetPoint_injective i
    apply C.pb.hom_ext
    · rw [← hm, ← hm, he]
    · rw [C.jetPoint_base, C.jetPoint_base]
  · apply Y.tangentVector_map_injective Q
    dsimp only
    rw [hm, Y.tangentVector_action, hm, C.jetPoint_action, Category.assoc, C.uq,
      Category.assoc]

#print axioms jetPoint_injective
#print axioms jetPoint_action
#print axioms exists_jetTangent
end TorsionFields.Geometry.Model.OpenChart
