import Research.Geometry.OpenChart
import Research.Geometry.TangentMatrixChange

/-! Projecting formal primes to the original scheme. Fixation of a field-valued
point above the image is independent of the chosen field, but is stronger than
fixation of the underlying prime. -/
noncomputable section
namespace TorsionFields.Geometry.Model.OpenChart
open AlgebraicGeometry CategoryTheory IsLocalRing ReturnComparison OpenDisk

variable {F : Type} [Field F]

/-- Test fixation over the residue field itself by cancelling the field extension. -/
private lemma fixed_iff_residue {X : Scheme.{0}} (g : X ⟶ X) (P : Spec (.of F) ⟶ X)
    {x : X} (hx : P (closedPoint F) = x) :
    P ≫ g = P ↔ X.fromSpecResidueField x ≫ g = X.fromSpecResidueField x := by
  subst x
  let r := Spec.map (Scheme.descResidueField (Scheme.stalkClosedPointTo P))
  have := Flat.epi_of_flat_of_surjective r
  have hr : r ≫ X.fromSpecResidueField (P (closedPoint F)) = P :=
    Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField F X P
  rw [← cancel_epi r, ← Category.assoc, hr]

variable {K : Type} [Field K] [NumberField K] {Y : Model K} {v : Place K}
  {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [CharZero O] [IsAdicComplete (maximalIdeal O) O] {J : Type} [Fintype J]
  (C : Y.OpenChart v p O J) (t : PrimeSpectrum (R O J))

abbrev image : Y.X := C.q (C.chart.formalPoint t)

lemma image_specializes : C.image t ⤳ C.q C.y := by
  have h := (specializes_closedPoint t).map C.chart.formalPoint.continuous
  rw [C.chart.formalPoint_closedPoint] at h
  exact h.map C.q.continuous

lemma image_act (a : C.returning) (t : PrimeSpectrum (R O J)) :
    C.image (PrimeSpectrum.comap (C.endo a).toRingHom t) = Y.ψ a.val (C.image t) := by
  have h : sp (C.endo a).toRingHom ≫ C.chart.formalPoint ≫ C.q =
      C.chart.formalPoint ≫ C.q ≫ Y.ψ a.val := by
    rw [← C.uq, ← Category.assoc C.chart.formalPoint,
      C.chart.formalPoint_comp (C.uπ _) (C.closed_fixed a), Category.assoc]
    rfl
  exact congrArg (fun f : Spec (.of (R O J)) ⟶ Y.X ↦ f t) h

lemma image_step : C.image (PrimeSpectrum.comap C.D.f t) = Y.ψ C.step (C.image t) := by
  rw [← C.endo_step]
  exact C.image_act C.prime t

local notation "ε" => algebraMap (R O J) t.asIdeal.ResidueField

lemma image_residue :
    (sp ε ≫ C.chart.formalPoint ≫ C.q) (closedPoint t.asIdeal.ResidueField) = C.image t := by
  have h : sp ε (closedPoint t.asIdeal.ResidueField) = t := by
    apply PrimeSpectrum.ext
    change Ideal.comap ε (maximalIdeal _) = _
    rw [maximalIdeal_eq_bot]
    exact Ideal.ker_algebraMap_residueField _
  exact congrArg (C.chart.formalPoint ≫ C.q) h

variable {t} [Algebra K F]

lemma image_eq_iff (a : Id K) (P : Y.Pt F) (hP : Y.tangentPoint P = C.image t) :
    Y.act a P = P ↔ sp ε ≫ C.chart.formalPoint ≫ C.q ≫ Y.ψ a = sp ε ≫ C.chart.formalPoint ≫ C.q := by
  rw [Subtype.ext_iff]
  change P.val ≫ Y.ψ a = P.val ↔ _
  rw [fixed_iff_residue _ _ hP, ← fixed_iff_residue _ _ (C.image_residue t),
    Category.assoc, Category.assoc]

/-- Pull back the equality of field-valued points through the Cartesian square.
The base coordinate agrees because all operators are over `O`. -/
theorem image_fixed_iff (a : C.returning) (P : Y.Pt F) (hP : Y.tangentPoint P = C.image t) :
    Y.act a.val P = P ↔ ∀ u, C.endo a u - u ∈ t.asIdeal := by
  rw [C.image_eq_iff a.val P hP]
  refine Iff.trans ?_ (C.chart.formalPoint_prime_fixed_iff t (C.uπ _) (C.closed_fixed a))
  constructor
  · intro h
    apply C.pb.hom_ext
    · simpa only [Category.assoc, C.uq] using h
    · simp only [Category.assoc, C.uπ]
  · intro h
    simpa only [Category.assoc, C.uq] using congrArg (· ≫ C.q) h

#print axioms image_specializes
#print axioms image_act
#print axioms image_step
#print axioms image_residue
#print axioms image_eq_iff
#print axioms image_fixed_iff
end TorsionFields.Geometry.Model.OpenChart
