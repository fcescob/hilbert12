import Research.Geometry.SliceJetBridgeBase
import Research.Geometry.SliceSmooth
import Research.Geometry.SliceJetTransfer

/-! Jet rigidity on a source slice from the finite-orbit field of a second
model. All smoothness and étaleness conditions are at horizontal points. -/
noncomputable section
namespace TorsionFields.Geometry.Disk
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter NumberField IsLocalRing
open ReturnComparison Rigidity.InverseSpectrum

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
  {Y Y' : Model K} [IsProper Y'.π]
  {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsPrecomplete (maximalIdeal O) O] [Finite (ResidueField O)]
  {F : Type} [Field F] [Algebra K F] [Algebra O F] [IsFractionRing O F]
  {g : Spec (.of O) ⟶ Base K} {X Z : Scheme.{0}} [IsReduced Z]
  {j : X ⟶ pullback Y.π g} [IsClosedImmersion j]
  {j' : Z ⟶ pullback Y'.π g} [IsClosedImmersion j'] {h : X ⟶ Z}
  {z : Spec (.of O) ⟶ X} {f' : Z ⟶ Z} [IsDominant f']
  {v : Place K} {r d : ℕ} {u : IdeleGroup K}
  (hg : sp (algebraMap O F) ≫ g = genericMap K F)
  (hv : g (closedPoint O) = ⟨v.asIdeal, inferInstance⟩)
  (hcard : Nat.card (ResidueField O) = norm v ^ d) (hdiv : d ∣ r) (hr : 0 < r)
  (M : MovingIdeals u) (hfix : Fixes (recK K u) Y'.finiteField)
  {f : X ⟶ X} (hf : f ≫ j = j ≫ Y.baseEnd g (primeId v ^ r))
  (hf' : f' ≫ j' = j' ≫ Y'.baseEnd g (primeId v ^ r))
  (ho : h ≫ j' ≫ pullback.snd Y'.π g = j ≫ pullback.snd Y.π g)
  (hz : z ≫ j ≫ pullback.snd Y.π g = 𝟙 _) (hzf : z ≫ f = z) (hzf' : (z ≫ h) ≫ f' = z ≫ h)
  (het : ∃ U : X.Opens, z (⊥ : PrimeSpectrum O) ∈ U ∧ Etale (U.ι ≫ h))
  (hs : ∃ U : Z.Opens, (z ≫ h) (⊥ : PrimeSpectrum O) ∈ U ∧
    Smooth (U.ι ≫ j' ≫ pullback.snd Y'.π g))
  (he' : ∃ U : Z.Opens, (z ≫ h) (⊥ : PrimeSpectrum O) ∈ U ∧ Etale (U.ι ≫ f'))
  (hlate : ∀ᶠ n in atTop, ∃ (U : X ⟶ X) (V : Z ⟶ Z),
    U ≫ j = j ≫ Y.baseEnd g (M.a n) ∧ V ≫ j' = j' ≫ Y'.baseEnd g (M.a n) ∧
    z ≫ U = z ∧ U ≫ h = h ≫ V)

include hg hv hcard hdiv hr M hfix hf' ho hz hzf' het hs he' hlate

/-- Convergence on the target transfers to the source by generic étaleness.
The two prime-power maps do not need to be intertwined for this step. -/
theorem slice_jets_via_target :
    ∃ (U : Level K → (X ⟶ X)) (hU : ∀ n, U n (z (closedPoint O)) = z (closedPoint O)),
      (∀ᶠ n in atTop, U n ≫ j = j ≫ Y.baseEnd g (M.a n)) ∧
      JetsTendstoId (sectionPrime z (z (closedPoint O)) rfl) atTop (fun n => loop (U n) _ (hU n)) := by
  have hz' : (z ≫ h) ≫ j' ≫ pullback.snd Y'.π g = 𝟙 _ := by rw [Category.assoc, ho, hz]
  have he := etaleAt_loop_of_etale_generic hzf' he'
  have hd := completed_domain_of_smooth_generic F hz' hs
  obtain ⟨U, V, hV, hu, hcomm, hU, hj⟩ :=
    target_slice_jets M F hg hv hcard hdiv hr hfix hf' ho hz hzf' he hd hlate
  have hy (n) : U n (z (closedPoint O)) = z (closedPoint O) := fixed_reduction (hu n) rfl
  exact ⟨U, hy, hU, jetsTendstoId_of_etale h ho hz het hy hV
    (Eventually.of_forall hu) (Eventually.of_forall hcomm) hj⟩

variable [IsProper Y.π] [IsReduced X] [IsDominant f]
  {D : Type} [Field D] [Algebra K D] {e : D →+* F} {P : Y.Pt D} {G : Spec (.of F) ⟶ X}
  (hG : G ≫ j ≫ pullback.fst Y.π g = sp e ≫ P.val)
include hf hzf hG

/-- A point on the source slice lying over the section under a positive
prime-power return is eventually fixed by the moving ideals. -/
theorem eventually_act_of_dvr_slices (hGf : G ≫ f = sp (algebraMap O F) ≫ z) :
    ∀ᶠ n in atTop, Y.act (M.a n) P = P := by
  obtain ⟨U, hU, hu, hj⟩ := slice_jets_via_target hg hv hcard hdiv hr M hfix hf' ho hz hzf'
    het hs he' hlate
  exact eventually_act_of_jets_on_slice_inverse hv hr M hf hu hz hzf rfl hU hj hG hGf

/-- Alternatively the inverse equation can be checked on the original
field-valued points before embedding into the fraction field. -/
theorem eventually_act_of_dvr_slices_of_act
    (hGo : G ≫ j ≫ pullback.snd Y.π g = sp (algebraMap O F)) {Q : Y.Pt D}
    (hzZ : sp (algebraMap O F) ≫ z ≫ j ≫ pullback.fst Y.π g = sp e ≫ Q.val)
    (hP : Y.act (primeId v ^ r) P = Q) : ∀ᶠ n in atTop, Y.act (M.a n) P = P := by
  obtain ⟨U, hU, hu, hj⟩ := slice_jets_via_target hg hv hcard hdiv hr M hfix hf' ho hz hzf'
    het hs he' hlate
  exact eventually_act_of_jets_on_slice_inverse_of_act hv hr M hf hu hz hzf rfl hU hj hG hGo hzZ hP

#print axioms slice_jets_via_target
#print axioms eventually_act_of_dvr_slices
#print axioms eventually_act_of_dvr_slices_of_act
end TorsionFields.Geometry.Disk
