import Research.Geometry.SliceJetBridgeDVR

/-! Passage from the finite-orbit field of the target to a source inverse
point over the completion at any place of a number field. -/
noncomputable section
namespace TorsionFields.Geometry.Disk
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter NumberField IsLocalRing
open ReturnComparison VerticalBranch

variable {K D : Type} [Field K] [NumberField K] [Algebra K ℂ] [Field D] [NumberField D]
  [Algebra K D] (w : Place D)
local notation "O" => (w.adicCompletionIntegers D : Type)
local notation "F" => w.adicCompletion D
local notation "g" => completionBase (K := K) w

variable {Y Y' : Model K} [IsProper Y.π] [IsProper Y'.π]
  {X Z : Scheme.{0}} [IsReduced X] [IsReduced Z]
  {j : X ⟶ pullback Y.π (completionBase w)} [IsClosedImmersion j]
  {j' : Z ⟶ pullback Y'.π (completionBase w)} [IsClosedImmersion j'] {h : X ⟶ Z}
  {z : Spec (.of (w.adicCompletionIntegers D)) ⟶ X}
  {f : X ⟶ X} [IsDominant f] {f' : Z ⟶ Z} [IsDominant f']
  {v : Place K} {r : ℕ} {u : IdeleGroup K}
  (hw : w.asIdeal.LiesOver v.asIdeal) (hdiv : w.asIdeal.inertiaDeg (𝓞 K) ∣ r) (hr : 0 < r)
  (M : MovingIdeals u) (hfix : Fixes (recK K u) Y'.finiteField)
  (hf : f ≫ j = j ≫ Y.baseEnd (completionBase w) (primeId v ^ r))
  (hf' : f' ≫ j' = j' ≫ Y'.baseEnd (completionBase w) (primeId v ^ r))
  (ho : h ≫ j' ≫ pullback.snd Y'.π (completionBase w) = j ≫ pullback.snd Y.π (completionBase w))
  (hz : z ≫ j ≫ pullback.snd Y.π (completionBase w) = 𝟙 _)
  (hzf : z ≫ f = z) (hzf' : (z ≫ h) ≫ f' = z ≫ h)
  (het : ∃ U : X.Opens, z (⊥ : PrimeSpectrum (w.adicCompletionIntegers D)) ∈ U ∧ Etale (U.ι ≫ h))
  (hs : ∃ U : Z.Opens, (z ≫ h) (⊥ : PrimeSpectrum (w.adicCompletionIntegers D)) ∈ U ∧
    Smooth (U.ι ≫ j' ≫ pullback.snd Y'.π (completionBase w)))
  (he' : ∃ U : Z.Opens, (z ≫ h) (⊥ : PrimeSpectrum (w.adicCompletionIntegers D)) ∈ U ∧
    Etale (U.ι ≫ f'))
  (hlate : ∀ᶠ n in atTop, ∃ (U : X ⟶ X) (V : Z ⟶ Z),
    U ≫ j = j ≫ Y.baseEnd (completionBase w) (M.a n) ∧
    V ≫ j' = j' ≫ Y'.baseEnd (completionBase w) (M.a n) ∧
    z ≫ U = z ∧ U ≫ h = h ≫ V)
  {P : Y.Pt D} {G : Spec (.of (w.adicCompletion D)) ⟶ X}
  (hG : G ≫ j ≫ pullback.fst Y.π (completionBase w) = sp (algebraMap D (w.adicCompletion D)) ≫ P.val)

include hw in
omit [Algebra K ℂ] in
private lemma finite_residue_of_liesOver : Finite (ResidueField O) :=
  Nat.finite_of_card_ne_zero (by
    rw [completionBase_card w hw]
    exact pow_ne_zero _ (Nat.card_pos (α := 𝓞 K ⧸ v.asIdeal)).ne')

include hw hdiv hr M hfix hf hf' ho hz hzf hzf' het hs he' hlate hG

/-- The extension of the inverse point on the source slice is sent to the
section by the specified prime power. Only the target field is fixed. -/
theorem eventually_act_of_completion_slices (hGf : G ≫ f = sp (algebraMap O F) ≫ z) :
    ∀ᶠ n in atTop, Y.act (M.a n) P = P := by
  have := adicCompletionIntegers_complete w
  have := finite_residue_of_liesOver w hw
  exact eventually_act_of_dvr_slices (completionBase_generic w) (completionBase_center w hw)
    (completionBase_card w hw) hdiv hr M hfix hf hf' ho hz hzf hzf' het hs he' hlate hG hGf

/-- A projected inverse relation over the number field also suffices. -/
theorem eventually_act_of_completion_slices_of_act
    (hGo : G ≫ j ≫ pullback.snd Y.π g = sp (algebraMap O F)) {Q : Y.Pt D}
    (hzZ : sp (algebraMap O F) ≫ z ≫ j ≫ pullback.fst Y.π g = sp (algebraMap D F) ≫ Q.val)
    (hP : Y.act (primeId v ^ r) P = Q) : ∀ᶠ n in atTop, Y.act (M.a n) P = P := by
  have := adicCompletionIntegers_complete w
  have := finite_residue_of_liesOver w hw
  exact eventually_act_of_dvr_slices_of_act (completionBase_generic w) (completionBase_center w hw)
    (completionBase_card w hw) hdiv hr M hfix hf hf' ho hz hzf hzf' het hs he' hlate hG hGo hzZ hP

#print axioms eventually_act_of_completion_slices
#print axioms eventually_act_of_completion_slices_of_act
end TorsionFields.Geometry.Disk
