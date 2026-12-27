import Research.Geometry.SliceJetInverse
import Research.Geometry.LowerEigenLimitBase

/-! Simultaneous restriction to two slices. The early terms of a moving
family can be filled by the identities on both schemes, retaining the
section and the intertwining identity at every index. -/
noncomputable section
namespace TorsionFields.Geometry.Disk
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter NumberField IsLocalRing
open ReturnComparison Rigidity.InverseSpectrum

variable {K : Type} [Field K] [NumberField K] {Y Y' : Model K}
  {O : Type} [CommRing O] {g : Spec (.of O) ⟶ Base K} {X Z : Scheme.{0}}
  {j : X ⟶ pullback Y.π g} {j' : Z ⟶ pullback Y'.π g} {h : X ⟶ Z}
  {z : Spec (.of O) ⟶ X} {u : IdeleGroup K} (M : MovingIdeals u)
  (hlate : ∀ᶠ n in atTop, ∃ (U : X ⟶ X) (V : Z ⟶ Z),
    U ≫ j = j ≫ Y.baseEnd g (M.a n) ∧ V ≫ j' = j' ≫ Y'.baseEnd g (M.a n) ∧
    z ≫ U = z ∧ U ≫ h = h ≫ V)

include hlate in
lemma choose_slice_lifts :
    ∃ (U : Level K → (X ⟶ X)) (V : Level K → (Z ⟶ Z)),
      (∀ n, z ≫ U n = z) ∧ (∀ n, (z ≫ h) ≫ V n = z ≫ h) ∧ (∀ n, U n ≫ h = h ≫ V n) ∧
      (∀ᶠ n in atTop, U n ≫ j = j ≫ Y.baseEnd g (M.a n)) ∧
      ∀ᶠ n in atTop, V n ≫ j' = j' ≫ Y'.baseEnd g (M.a n) := by
  obtain ⟨m, hm⟩ := eventually_atTop.mp hlate
  have hex (n : Level K) : ∃ (U : X ⟶ X) (V : Z ⟶ Z),
      z ≫ U = z ∧ U ≫ h = h ≫ V ∧ (m ≤ n → U ≫ j = j ≫ Y.baseEnd g (M.a n) ∧
        V ≫ j' = j' ≫ Y'.baseEnd g (M.a n)) := by
    by_cases hn : m ≤ n
    · obtain ⟨U, V, hu, hv, hz, he⟩ := hm n hn
      exact ⟨U, V, hz, he, fun _ => ⟨hu, hv⟩⟩
    · exact ⟨𝟙 _, 𝟙 _, Category.comp_id _, by rw [Category.id_comp, Category.comp_id],
        fun hmn => (hn hmn).elim⟩
  choose U V hu he hUV using hex
  refine ⟨U, V, hu, fun n => ?_, he, (eventually_ge_atTop m).mono fun n hn => (hUV n hn).1,
    (eventually_ge_atTop m).mono fun n hn => (hUV n hn).2⟩
  rw [Category.assoc, ← he n, ← Category.assoc, hu]

variable [IsDomain O] [IsDiscreteValuationRing O] [IsPrecomplete (maximalIdeal O) O]
  [Finite (ResidueField O)] [IsProper Y'.π] [IsClosedImmersion j'] [IsReduced Z]
  {f' : Z ⟶ Z} [IsDominant f'] [Algebra K ℂ] {v : Place K} {r d : ℕ}

/-- Apply finite-field rigidity only to the target slice. Neither properness
nor dominance of the source operator is used in this direction. -/
theorem target_slice_jets (F : Type) [Field F] [Algebra K F] [Algebra O F] [IsFractionRing O F]
    (hg : sp (algebraMap O F) ≫ g = genericMap K F)
    (hv : g (closedPoint O) = ⟨v.asIdeal, inferInstance⟩)
    (hcard : Nat.card (ResidueField O) = norm v ^ d) (hdiv : d ∣ r) (hr : 0 < r)
    (hfix : Fixes (recK K u) Y'.finiteField)
    (hf' : f' ≫ j' = j' ≫ Y'.baseEnd g (primeId v ^ r))
    (ho : h ≫ j' ≫ pullback.snd Y'.π g = j ≫ pullback.snd Y.π g)
    (hz : z ≫ j ≫ pullback.snd Y.π g = 𝟙 _) (hzf' : (z ≫ h) ≫ f' = z ≫ h)
    (he : EtaleAt (loop f' (h (z (closedPoint O))) (fixed_reduction hzf' rfl))
      (sectionPrime (z ≫ h) (h (z (closedPoint O))) rfl))
    (hd : let q := sectionPrime (z ≫ h) (h (z (closedPoint O))) rfl
      IsDomain (AdicCompletion (maximalIdeal (Localization.AtPrime q.asIdeal))
        (Localization.AtPrime q.asIdeal)))
    (hlate : ∀ᶠ n in atTop, ∃ (U : X ⟶ X) (V : Z ⟶ Z),
      U ≫ j = j ≫ Y.baseEnd g (M.a n) ∧ V ≫ j' = j' ≫ Y'.baseEnd g (M.a n) ∧
      z ≫ U = z ∧ U ≫ h = h ≫ V) :
    ∃ (U : Level K → (X ⟶ X)) (V : Level K → (Z ⟶ Z))
      (hV : ∀ n, V n (h (z (closedPoint O))) = h (z (closedPoint O))),
      (∀ n, z ≫ U n = z) ∧ (∀ n, U n ≫ h = h ≫ V n) ∧
      (∀ᶠ n in atTop, U n ≫ j = j ≫ Y.baseEnd g (M.a n)) ∧
      JetsTendstoId (sectionPrime (z ≫ h) (h (z (closedPoint O))) rfl) atTop
        (fun n => loop (V n) _ (hV n)) := by
  obtain ⟨U, V, hu, hv', hcomm, hU, hV⟩ := choose_slice_lifts M hlate
  have hVy (n) : V n (h (z (closedPoint O))) = h (z (closedPoint O)) := fixed_reduction (hv' n) rfl
  have hz' : (z ≫ h) ≫ j' ≫ pullback.snd Y'.π g = 𝟙 _ := by rw [Category.assoc, ho, hz]
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  exact ⟨U, V, hVy, hu, hcomm, hU, jets_of_fixing_finiteField F hg hv hπ.maximalIdeal_eq hπ.ne_zero
    hcard hdiv hr M hfix hf' hV hz' hzf' rfl (fixed_reduction hzf' rfl) hVy he hd⟩

#print axioms choose_slice_lifts
#print axioms target_slice_jets
end TorsionFields.Geometry.Disk
