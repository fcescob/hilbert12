import Research.Geometry.Anchor
import Research.Geometry.BlockTest
import Research.Geometry.FirstOrderBaseChange
import Research.Geometry.RecurringRow
import Research.Geometry.TangentDimension

/-! Simultaneous recurrence of a row set on a normalized inverse tree. -/
namespace TorsionFields.Geometry.Model
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter NumberField IsLocalRing
open scoped Classical

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {Y : Model K}
  {U : Y.X.Opens} {P : Y.Pt ℂ} {T : Set (Row K)} {d : ℕ}

/-- The basis carries multiplicities, even though its set of labels need not. -/
lemma HasRows.allowed_of_dim [Smooth (U.ι ≫ Y.π)] (h : Y.HasRows P T)
    (hP : Y.tangentPoint P ∈ U) (hdim : Y.dim ≤ ↑d) : ∀ B ∈ T, Allowed d B := by
  obtain ⟨E, _, _, _, _, i, Z, C, rfl, rfl⟩ := h
  have hr := (Y.finrank_tangentSpace_le_dim U _ hP).trans hdim
  rw [Y.finrank_tangentSpace_change, Module.finrank_eq_card_basis C.basis] at hr
  have hcard : Fintype.card C.J ≤ d := Nat.cast_le.mp hr
  rintro _ ⟨k, rfl⟩
  exact (C.allowed k).imp_right fun hb ↦ ⟨hb.1, hb.2.trans (Nat.mul_le_mul_left 2 hcard)⟩

lemma HasRows.nonempty (h : Y.HasRows P T) (hpos : 0 < Module.finrank ℂ (Y.TangentSpace P)) :
    T.Nonempty := by
  obtain ⟨E, _, _, _, _, i, Z, C, rfl, rfl⟩ := h
  rw [Y.finrank_tangentSpace_change, Module.finrank_eq_card_basis C.basis] at hpos
  have := Fintype.card_pos_iff.mp hpos
  exact Set.range_nonempty _

variable {x : Y.genericFiber} {m : ℕ} {fix : ∀ a : Id K, Y.geometricEnd K (a ^ m) x = x}
  {b z : Y.NormalPoint x}

lemma NormalReturns.returns_normalPush {S : Finset (Place K)} (hz : Y.NormalReturns fix S z)
    (hm : 0 < m) {v : Place K} (hv : v ∈ S) : Y.Returns (Y.normalPush z) v :=
  PoweredTerminal.project_return (Y.normalAction fix) Y Y.normalPush hm (Y.normalPush_normalAct fix)
    ((Y.normalReturns_iff fix S z).mp hz v hv)

/-- A single set of rows works on ancestors of `b` returning at any prescribed
finite list of primes. The ancestors and their coefficient fields may vary. -/
def NormalRowAnchors (Y : Model K) {x : Y.genericFiber} {m : ℕ}
    (fix : ∀ a : Id K, Y.geometricEnd K (a ^ m) x = x) (b : Y.NormalPoint x)
    (U : Y.X.Opens) (T : Set (Row K)) : Prop :=
  ∀ R : Finset (Place K), ∃ (z : Y.NormalPoint x) (g : Id K),
    Y.normalAct fix g z = b ∧ Y.tangentPoint (Y.normalPush z) ∈ U ∧
    Y.NormalReturns fix R z ∧ Y.HasRows (Y.normalPush z) T ∧ Y.FiniteOrbit (Y.normalPush z)

lemma NormalRowAnchors.nonempty (h : Y.NormalRowAnchors fix b U T)
    (hpos : ∀ P : Y.Pt ℂ, Y.tangentPoint P ∈ U → 0 < Module.finrank ℂ (Y.TangentSpace P)) :
    T.Nonempty := by
  obtain ⟨z, _, _, hU, _, hr, _⟩ := h ∅
  exact hr.nonempty (hpos _ hU)

/-- Request all places over the selected rational blocks simultaneously, before
choosing the anchor. -/
lemma NormalRowAnchors.returnsAbove (h : Y.NormalRowAnchors fix b U T) (hm : 0 < m)
    (S : Finset (Place ℚ)) : ∃ P : Y.Pt ℂ, Y.tangentPoint P ∈ U ∧ Y.FiniteOrbit P ∧
      Y.HasRows P T ∧ ∀ ℓ ∈ S, Y.ReturnsAbove P ℓ := by
  obtain ⟨z, _, _, hU, hz, hr, ho⟩ := h (S.biUnion (placesAbove K))
  exact ⟨Y.normalPush z, hU, ho, hr, fun ℓ hℓ v hv ↦ hz.returns_normalPush hm
    (Finset.mem_biUnion.mpr ⟨ℓ, hℓ, mem_placesAbove.mpr hv⟩)⟩

variable [IsProper Y.π]

lemma finiteOrbit_normalPush_of_terminal (hm : 0 < m)
    (hb : PoweredTerminal (Y.normalAction fix) b) {g : Id K} (hg : Y.normalAct fix g z = b) :
    Y.FiniteOrbit (Y.normalPush z) := by
  have ho := (PoweredTerminal.project (Y.normalAction fix) Y Y.normalPush hm
    (Y.normalPush_normalAct fix) hb).2.1
  rw [← hg, Y.normalPush_normalAct, Y.finiteOrbit_act_iff] at ho
  exact ho

/-- Finite pigeonhole on the directed set of finite tests. A cofinal choice
suffices because the prime-return condition can be restricted to a sublist. -/
theorem exists_normalRowAnchors_of_frames (hm : 0 < m)
    (hb : PoweredTerminal (Y.normalAction fix) b) (hd : Y.DensePrimeTrees fix b)
    (hU : ∃ z : Y.NormalPoint x, Y.tangentPoint (Y.normalPush z) ∈ U)
    (hrows : ∀ P : Y.Pt ℂ, Y.FiniteOrbit P → Y.tangentPoint P ∈ U → ∃ T, Y.HasRows P T) :
    ∃ T, Y.NormalRowAnchors fix b U T := by
  let V := (Y.normalProjection x ≫ pullback.fst Y.π (genericMap K K)) ⁻¹ᵁ U
  obtain ⟨z₀, hz₀⟩ := hU
  have : Nonempty V := ⟨⟨z₀.val (closedPoint ℂ), hz₀⟩⟩
  have h : ∃ᶠ R : Finset (Place K) in atTop, ∃ (T : Set (Row K)) (z : Y.NormalPoint x) (g : Id K),
      Y.normalAct fix g z = b ∧ Y.tangentPoint (Y.normalPush z) ∈ U ∧
      Y.NormalReturns fix R z ∧ Y.HasRows (Y.normalPush z) T ∧ Y.FiniteOrbit (Y.normalPush z) := by
    refine (Eventually.of_forall fun R ↦ ?_).frequently
    obtain ⟨z, g, hz, hg, hr⟩ := Y.exists_normal_anchor fix hm hd hb R V
    have ho := finiteOrbit_normalPush_of_terminal hm hb hg
    obtain ⟨T, ht⟩ := hrows _ ho hz
    exact ⟨T, z, g, hg, hz, hr, ht, ho⟩
  obtain ⟨T, ht⟩ := frequently_exists.mp h
  refine ⟨T, fun R ↦ ?_⟩
  obtain ⟨S, hRS, z, g, hg, hz, hr, ht, ho⟩ := frequently_atTop.mp ht R
  exact ⟨z, g, hg, hz, fun v hv ↦ hr v (hRS hv), ht, ho⟩

lemma NormalRowAnchors.subset_admitted [IsReduced Y.X] [Smooth (U.ι ≫ Y.π)]
    (h : Y.NormalRowAnchors fix b U T) (hm : 0 < m)
    (hsurj : ∀ a, Function.Surjective (Y.geometricEnd K a)) (he : Y.GenericEtaleOn U)
    (hdim : Y.dim ≤ ↑d) : T ⊆ Y.admitted d := by
  have hf := rowFields_le_of_recurring hsurj he T (h.returnsAbove hm)
  obtain ⟨z, _, _, hU, _, hr, _⟩ := h ∅
  intro B hB
  exact ⟨hr.allowed_of_dim hU hdim B hB, le_trans (le_iSup₂ (f := fun C _ ↦ rowField C) B hB) hf⟩

#print axioms HasRows.allowed_of_dim
#print axioms NormalRowAnchors.nonempty
#print axioms NormalRowAnchors.returnsAbove
#print axioms finiteOrbit_normalPush_of_terminal
#print axioms exists_normalRowAnchors_of_frames
#print axioms NormalRowAnchors.subset_admitted
end TorsionFields.Geometry.Model
