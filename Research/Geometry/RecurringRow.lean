import Research.Geometry.Anchor
import Research.Geometry.LowerEigenLimit
import Research.Geometry.RecurringRowBase

/-! A row occurring on anchors over arbitrary finite lists of places gives an
actual subfield of the finite-orbit field. The anchor, the frame and the
coefficient field may change with the list. -/
namespace TorsionFields.Geometry.Model
open AlgebraicGeometry CategoryTheory Filter NumberField DiagonalKernel Rigidity.CM
open scoped Classical Topology

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {Y : Model K}
  [IsProper Y.π] [IsReduced Y.X] {U : Y.X.Opens} [Smooth (U.ι ≫ Y.π)]
  (hsurj : ∀ a, Function.Surjective (Y.geometricEnd K a)) (he : Y.GenericEtaleOn U)

include hsurj he

/-- The diagonal test uses all prolongations of each target. Only the return
at the contraction of the particular prolongation is needed for its limit. -/
theorem mem_diagonal_of_recurring_row (B : Row K)
    (h : ∀ T : Finset (Place ℚ), ∃ (P : Y.Pt ℂ) (S : Set (Row K)),
      Y.tangentPoint P ∈ U ∧ Y.FiniteOrbit P ∧ Y.HasRows P S ∧ B ∈ S ∧
      ∀ ℓ ∈ T, Y.ReturnsAbove P ℓ)
    (u : IdeleGroup K) (hfix : Fixes (recK K u) Y.finiteField) : u ∈ diagonal (indicator B) := by
  obtain ⟨M⟩ := movingIdeals_nonempty u
  refine mem_diagonal_of_principal_ratio_limits B u (fun n => idealIdele K (M.a n)) M.α
    M.tendsto_error M.eventually_component ?_
  intro T
  obtain ⟨P, S, hP, hfin, hrows, hB, hret⟩ := h T
  obtain ⟨D, _, _, _, _, i, Z, C, rfl, rfl⟩ := hrows
  obtain ⟨k, rfl⟩ := hB
  rw [Y.tangentPoint_change] at hP
  have hact := Disk.eventually_act_of_finiteOrbit Y M hfix ((Y.finite_orbit_change i Z).mp hfin)
  have hdom := M.eventually_mem_restrictAway (C.χ k) C.m hact
  let θ := (IdealCharacter.ofSubmonoid (C.χ k)).restrictAway C.m
  refine ⟨D, inferInstance, inferInstance, i.restrictScalars ℚ, C.j, fun n => θ.value (M.a n),
    C.b k, C.labels, C.pos k, (C.law k).eventually_moving_ratio M hdom, ?_⟩
  intro ℓ hℓ w
  let v : Place K := finitePlaceBelow w.val
  have hv : finitePlaceBelow (K := ℚ) v = ℓ :=
    (finitePlaceBelow_finitePlaceBelow w.val).trans w.property
  have hw : w.val.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  exact (Y.tangentVector Z (C.basis k)).tendsto_eigen_of_returns hsurj he hP i w.val hw
    (hret ℓ hℓ v hv) ((Y.tangentVector_nonzero_iff Z _).mpr (C.basis.ne_zero k))
    (C.eigen k) M hfix hact

/-- No common anchor or uniform exponent over all target places is required. -/
theorem rowFields_le_of_recurring (S : Set (Row K))
    (h : ∀ T : Finset (Place ℚ), ∃ P : Y.Pt ℂ, Y.tangentPoint P ∈ U ∧ Y.FiniteOrbit P ∧
      Y.HasRows P S ∧ ∀ ℓ ∈ T, Y.ReturnsAbove P ℓ) : rowFields S ≤ Y.finiteField := by
  have hS : ∀ B ∈ S, B = Set.univ ∨ HalfRow B := by
    obtain ⟨P, _, _, ⟨D, _, _, _, _, i, Z, C, _, rfl⟩, _⟩ := h ∅
    rintro _ ⟨k, rfl⟩
    exact (C.allowed k).imp_right And.left
  apply (le_iff_recK_fixes (rowFields_le_KAb S) Y.finiteField_le_KAb).mpr
  intro u hfix
  apply (recK_fixes_rowFields_iff hS u).mpr
  intro B hB
  refine mem_diagonal_of_recurring_row hsurj he B (fun T => ?_) u hfix
  obtain ⟨P, hP, hfin, hrows, hret⟩ := h T
  exact ⟨P, S, hP, hfin, hrows, hB, hret⟩

#print axioms mem_diagonal_of_recurring_row
#print axioms rowFields_le_of_recurring
end TorsionFields.Geometry.Model
