import Research.Geometry.OpenChart
import Research.Geometry.StableClosureBase
import Research.Geometry.TangentMatrix

/-! Control of an arithmetic component by the generic point of its formal chart. -/
noncomputable section
namespace TorsionFields.Geometry.Model.OpenChart
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
open ReturnComparison OpenDisk

local instance (O J : Type) [CommRing O] [IsDomain O] : IsDomain (MvPowerSeries J O) :=
  NoZeroDivisors.to_isDomain _

variable {K O J : Type} [Field K] [NumberField K] {Y : Model K} {v : Place K}
  {p : ℕ} [Fact p.Prime] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [CharZero O] [IsAdicComplete (maximalIdeal O) O] [Fintype J] (C : Y.OpenChart v p O J)
  {x : Y.X} {U : Y.X.Opens}

/-- The generic point of the formal chart specializes to every generalization
of the center downstairs. Flatness of the projection lifts the generalization
and separatedness for the maximal-ideal filtration embeds the stalk in its completion. -/
theorem formalPoint_generic_specializes (hx : x ⤳ C.q C.y) :
    (C.chart.formalPoint ≫ C.q) (⊥ : PrimeSpectrum (R O J)) ⤳ x := by
  obtain ⟨z, hz, rfl⟩ := Flat.generalizingMap C.q hx
  have hz' : z ∈ Set.range (C.X.fromSpecStalk C.y) := by rw [Scheme.range_fromSpecStalk]; exact hz
  obtain ⟨t, rfl⟩ := hz'
  let A := C.X.presheaf.stalk C.y
  let j := C.chart.ringEquiv.toRingHom.comp (algebraMap A (AdicCompletion (maximalIdeal A) A))
  have hj : Function.Injective j :=
    C.chart.ringEquiv.injective.comp (AdicCompletion.of_injective (maximalIdeal A) A)
  have h : PrimeSpectrum.comap j ⊥ ⤳ (t : PrimeSpectrum A) := by
    apply (PrimeSpectrum.le_iff_specializes _ _).mp
    change Ideal.comap j ⊥ ≤ t.asIdeal
    rw [Ideal.comap_bot_of_injective j hj]
    exact bot_le
  exact (h.map (C.X.fromSpecStalk C.y).continuous).map C.q.continuous

/-- If a neighborhood of the center belongs to one component, the generic
point of the chart maps to that component's generic point. -/
theorem formalPoint_generic_eq (hzU : C.q C.y ∈ U) (hU : (U : Set Y.X) ⊆ closure {x}) :
    (C.chart.formalPoint ≫ C.q) (⊥ : PrimeSpectrum (R O J)) = x := by
  have h := C.formalPoint_generic_specializes (specializes_iff_mem_closure.mpr (hU hzU))
  refine (h.antisymm (specializes_iff_mem_closure.mpr (hU ?_))).eq
  apply (h.trans (specializes_iff_mem_closure.mpr (hU hzU))).mem_open U.isOpen hzU

private theorem fixes_generic (a : C.returning) (ha : Function.Injective (C.endo a).toRingHom) :
    Y.ψ a.val ((C.chart.formalPoint ≫ C.q) (⊥ : PrimeSpectrum (R O J))) =
      (C.chart.formalPoint ≫ C.q) (⊥ : PrimeSpectrum (R O J)) := by
  have he : (C.chart.formalPoint ≫ C.q) ≫ Y.ψ a.val =
      sp (C.endo a).toRingHom ≫ C.chart.formalPoint ≫ C.q := by
    rw [Category.assoc, ← C.uq, ← Category.assoc,
      C.chart.formalPoint_comp (C.uπ _) (C.closed_fixed a), Category.assoc]
    rfl
  let t : Spec (.of (R O J)) := (⊥ : PrimeSpectrum (R O J))
  have ht : sp (C.endo a).toRingHom t = t :=
    PrimeSpectrum.ext (Ideal.comap_bot_of_injective _ ha)
  change ((C.chart.formalPoint ≫ C.q) ≫ Y.ψ a.val) t = _
  rw [he, Scheme.Hom.comp_apply, ht]

theorem step_fixes_generalization (hzU : C.q C.y ∈ U) (hU : (U : Set Y.X) ⊆ closure {x}) :
    Y.ψ C.step x = x := by
  rw [← C.formalPoint_generic_eq hzU hU]
  exact C.fixes_generic C.prime (by rw [C.endo_step]; exact C.D.f_injective)

variable [d : DecidableEq J]

private lemma injective_endo (a : C.returning) (ha : IsUnit (C.linear a)) :
    Function.Injective (C.endo a).toRingHom := by
  have he := congrArg (fun e : DecidableEq J ↦ letI := e; IsUnit (C.linear a))
    (Subsingleton.elim d (Classical.typeDecidableEq J))
  exact injective_of_isUnit_jacobian (g := C.endo a) (C.constant a) (he.mp ha)

theorem iso_fixes_generalization (hzU : C.q C.y ∈ U) (hU : (U : Set Y.X) ⊆ closure {x})
    (a : C.returning) (ha : IsUnit (C.linear a)) : Y.ψ a.val x = x := by
  rw [← C.formalPoint_generic_eq hzU hU]
  exact C.fixes_generic a (C.injective_endo a ha)

/-- Equality on the formal chart after precomposition by a return with unit
linear part implies equality at all field-valued points on the component.
Only the chosen center needs to admit the return. -/
theorem act_eq_of_formalPoint (hx : x ⤳ C.q C.y) (a b : Id K) (c : C.returning)
    (hc : IsUnit (C.linear c))
    (he : C.chart.formalPoint ≫ C.q ≫ Y.ψ c.val ≫ Y.ψ a =
      C.chart.formalPoint ≫ C.q ≫ Y.ψ c.val ≫ Y.ψ b)
    {F : Type} [Field F] [Algebra K F] (P : Y.Pt F) (hP : Y.tangentPoint P ∈ closure {x}) :
    Y.act a P = Y.act b P := by
  have : Y.X.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← terminal.comp_from Y.π]
    infer_instance
  let i := equalizer.ι (Y.ψ a) (Y.ψ b)
  let f := (C.chart.formalPoint ≫ C.q) ≫ Y.ψ c.val
  have hf : f ≫ Y.ψ a = f ≫ Y.ψ b := by simpa only [f, Category.assoc] using he
  let t : Spec (.of (R O J)) := (⊥ : PrimeSpectrum (R O J))
  have ht : f t ∈ Set.range i :=
    ⟨equalizer.lift f hf t, congrArg (fun g : Spec (.of (R O J)) ⟶ Y.X ↦ g t)
      (equalizer.lift_ι f hf)⟩
  have hs : f t ⤳ Y.tangentPoint P := by
    have h := C.fixes_generic c (C.injective_endo c hc)
    change Y.ψ c.val ((C.chart.formalPoint ≫ C.q) (⊥ : PrimeSpectrum (R O J))) ⤳ _
    rw [h]
    exact (C.formalPoint_generic_specializes hx).trans (specializes_iff_mem_closure.mpr hP)
  obtain ⟨Q, hQ⟩ := StableClosure.exists_lift i P.val (by
    rintro _ ⟨z, rfl⟩
    rw [Subsingleton.elim z (closedPoint F)]
    exact hs.mem_closed i.isClosedEmbedding.isClosed_range ht)
  apply Subtype.ext
  change P.val ≫ Y.ψ a = P.val ≫ Y.ψ b
  rw [← hQ, Category.assoc, Category.assoc, equalizer.condition]

#print axioms formalPoint_generic_specializes
#print axioms formalPoint_generic_eq
#print axioms step_fixes_generalization
#print axioms iso_fixes_generalization
#print axioms act_eq_of_formalPoint
end TorsionFields.Geometry.Model.OpenChart
