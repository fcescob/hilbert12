import Research.Geometry.ChartTangentSeries

/-! Geometric realization of formal first jets. The pullback retains all
first-order information because the component on the base is fixed. -/
noncomputable section
namespace TorsionFields.Geometry.Model.SplitChart
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
open ReturnComparison Disk Rigidity.Chart ChartTangent
open scoped Classical Matrix

variable {K D : Type} [Field K] [NumberField K] [Field D] [Algebra K D]
  {p : ℕ} [Fact p.Prime] {Y : Model K} {P : Y.Pt D} {ι : D →+* ℚ_[p]} {v : Place K}
  {J : Type} [Fintype J] (C : Y.SplitChart P ι v J)

abbrev source := pullback Y.π C.g
abbrev projection := pullback.fst Y.π C.g
abbrev Germ : Type := C.source.presheaf.stalk C.y

local notation "κ" => (PadicInt.Coe.ringHom (p := p))

/-- Taylor series of an actual germ on the integral pullback. -/
def taylor : C.Germ →+* MvPowerSeries J ℤ_[p] :=
  C.chart.ringEquiv.toRingHom.comp (algebraMap C.Germ (AdicCompletion (maximalIdeal C.Germ) C.Germ))

lemma taylor_base (r : ℤ_[p]) : C.taylor (stalkBase C.π C.y r) = MvPowerSeries.C r :=
  C.chart.apply_base r

lemma taylor_constant (r : C.Germ) :
    MvPowerSeries.constantCoeff (C.taylor r) = sectionEval C.z C.y rfl r := by
  have := LocallyOfFiniteType.isLocallyNoetherian C.π
  have h := C.chart.evalSeries_pointEquiv
    (CenteredPoint.ofSection ℤ_[p] C.section_eq rfl) (C.taylor r)
  rw [C.origin, evalSeries_zero, Algebra.algebraMap_self, RingHom.id_apply] at h
  rw [h, taylor, RingHom.comp_apply]
  change (CenteredPoint.ofSection ℤ_[p] C.section_eq rfl).completedEval
    (C.chart.ringEquiv.symm (C.chart.ringEquiv _)) = _
  rw [RingEquiv.symm_apply_apply, CenteredPoint.completedEval_ofSection]
  rfl

lemma taylor_loop (a : Y.returnSubmonoid P) (r : C.Germ) :
    C.taylor (loop (Y.baseEnd C.g a.val) C.y (C.closed_fixed a) r) =
      (C.taylor r).subst (C.series a) := by
  have := LocallyOfFiniteType.isLocallyNoetherian C.π
  unfold series
  rw [← C.chart.coordEnd_eq_subst (Y.baseEnd_snd C.g a.val) (C.closed_fixed a) (C.constant a),
    Chart.coordEnd_apply]
  change _ = C.chart.ringEquiv (Disk.map _ (C.chart.ringEquiv.symm (C.chart.ringEquiv _)))
  rw [RingEquiv.symm_apply_apply, Disk.map_algebraMap]
  rfl

/-- Evaluate jets at arbitrary generic parameter velocities. -/
def jetEval (x : J → ℚ_[p]) : C.Germ →+* DualNumber ℚ_[p] := (jet κ x).comp C.taylor

lemma jetEval_snd (x : J → ℚ_[p]) (r : C.Germ) :
    (C.jetEval x r).snd = ChartTangent.linear κ (C.taylor r) x := rfl

lemma jetEval_reduce (x : J → ℚ_[p]) : (Dual.reduce ℚ_[p]).comp (C.jetEval x) =
    (κ).comp (sectionEval C.z C.y rfl) := RingHom.ext fun r => congrArg κ (C.taylor_constant r)

lemma jetEval_base (x : J → ℚ_[p]) : (C.jetEval x).comp (stalkBase C.π C.y) =
    (Dual.base ℚ_[p]).comp κ := by
  apply RingHom.ext
  intro r
  rw [jetEval, RingHom.comp_apply, RingHom.comp_apply, C.taylor_base, jet_base]
  rfl

lemma jetEval_action (a : Y.returnSubmonoid P) (x : J → ℚ_[p]) :
    (C.jetEval x).comp (loop (Y.baseEnd C.g a.val) C.y (C.closed_fixed a)) =
      C.jetEval ((jacobian (C.series a)).map κ *ᵥ x) := by
  apply RingHom.ext
  intro r
  simp only [jetEval, RingHom.comp_apply, C.taylor_loop, jet_subst κ (C.constant a)]

/-- Dual-number point on the base change, constructed from its first jet. -/
def jetPoint (x : J → ℚ_[p]) : Spec (.of (DualNumber ℚ_[p])) ⟶ C.source :=
  sp (C.jetEval x) ≫ C.source.fromSpecStalk C.y

lemma jetPoint_reduce (x : J → ℚ_[p]) : sp (Dual.reduce ℚ_[p]) ≫ C.jetPoint x = sp κ ≫ C.z := by
  rw [jetPoint, ← Category.assoc, ← sp_comp, jetEval_reduce, sp_comp, Category.assoc, sp_sectionEval]

lemma jetPoint_base (x : J → ℚ_[p]) : C.jetPoint x ≫ C.π = sp (Dual.base ℚ_[p]) ≫ sp κ := by
  rw [jetPoint, Category.assoc, ← sp_stalkBase, ← sp_comp, jetEval_base, sp_comp]

lemma jetPoint_action (a : Y.returnSubmonoid P) (x : J → ℚ_[p]) :
    C.jetPoint ((jacobian (C.series a)).map κ *ᵥ x) = C.jetPoint x ≫ Y.baseEnd C.g a.val := by
  rw [jetPoint, ← jetEval_action, sp_comp, Category.assoc, loop_fromSpecStalk, ← Category.assoc]
  rfl

/-- The generic dual point on the original integral model. -/
def genericJet (x : J → ℚ_[p]) : Spec (.of (DualNumber ℚ_[p])) ⟶ Y.X := C.jetPoint x ≫ C.projection

lemma genericJet_reduce (x : J → ℚ_[p]) :
    sp (Dual.reduce ℚ_[p]) ≫ C.genericJet x = sp ι ≫ P.val := by
  rw [genericJet, ← Category.assoc, jetPoint_reduce, Category.assoc]
  exact C.generic_eq

lemma genericJet_over (x : J → ℚ_[p]) :
    C.genericJet x ≫ Y.π = sp (Dual.base ℚ_[p]) ≫ sp ι ≫ genericMap K D := by
  rw [genericJet, Category.assoc, projection, pullback.condition, ← Category.assoc,
    C.jetPoint_base, Category.assoc, ← P.property, ← Category.assoc (sp ι), ← C.generic_eq,
    Category.assoc (sp (algebraMap ℤ_[p] ℚ_[p])), Category.assoc C.z, pullback.condition,
    ← Category.assoc C.z, C.section_eq, Category.id_comp]
  rfl

lemma genericJet_action (a : Y.returnSubmonoid P) (x : J → ℚ_[p]) :
    C.genericJet ((jacobian (C.series a)).map κ *ᵥ x) = C.genericJet x ≫ Y.ψ a.val := by
  rw [genericJet, jetPoint_action, Category.assoc, projection, Y.baseEnd_fst, ← Category.assoc]
  rfl

/-- On the centered disk the first jets of actual germs already have full
rank over the integers. -/
theorem exists_unimodular_germs [DecidableEq J] :
    ∃ r : J → C.Germ, IsUnit (jacobian fun i => C.taylor (r i)) := by
  have := LocallyOfFiniteType.isLocallyNoetherian C.π
  exact exists_unimodular_tests C.chart.ringEquiv

lemma jetEval_injective : Function.Injective C.jetEval := by
  obtain ⟨r, hr⟩ := C.exists_unimodular_germs
  have hu : IsUnit ((jacobian fun i => C.taylor (r i)).map κ) := hr.map (κ).mapMatrix
  intro x y he
  apply Matrix.mulVec_injective_of_isUnit hu
  funext i
  exact congrArg TrivSqZeroExt.snd (RingHom.congr_fun he (r i))

theorem genericJet_injective : Function.Injective C.genericJet := by
  intro x y h
  have he : C.jetPoint x = C.jetPoint y :=
    pullback.hom_ext h ((C.jetPoint_base x).trans (C.jetPoint_base y).symm)
  exact C.jetEval_injective (sp_inj ((cancel_mono (C.source.fromSpecStalk C.y)).mp he))

end TorsionFields.Geometry.Model.SplitChart

#print axioms TorsionFields.Geometry.Model.SplitChart.genericJet_action
#print axioms TorsionFields.Geometry.Model.SplitChart.genericJet_injective
