import Research.Geometry.InverseJetSchemePoints

/-! Return from jets to inverse points on a closed slice of the base change.
The ambient return need not be dominant, and the slice need not be preserved by
all ideal operators. The field of definition embeds in the local fraction field. -/
noncomputable section
namespace TorsionFields.Geometry.Disk
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter NumberField IsLocalRing
open ReturnComparison Rigidity.InverseSpectrum

variable {K D F : Type} [Field K] [NumberField K] [Field D] [Algebra K D] [Field F]
  {O : Type} [CommRing O] {Y : Model K} {g : Spec (CommRingCat.of O) ⟶ Base K}
  {X : Scheme.{0}} {j : X ⟶ pullback Y.π g} {f : X ⟶ X} {a : Id K}
  {G : Spec (CommRingCat.of F) ⟶ X} {e : D →+* F} {P : Y.Pt D}

private lemma slice_over (hf : f ≫ j = j ≫ Y.baseEnd g a) :
    f ≫ j ≫ pullback.snd Y.π g = j ≫ pullback.snd Y.π g := by
  rw [← Category.assoc, hf, Category.assoc, Y.baseEnd_snd]

private lemma slice_act (hG : G ≫ j ≫ pullback.fst Y.π g = sp e ≫ P.val)
    (hf : f ≫ j = j ≫ Y.baseEnd g a) :
    (G ≫ f) ≫ j ≫ pullback.fst Y.π g = sp e ≫ (Y.act a P).val := by
  rw [Category.assoc, ← Category.assoc f, hf, Category.assoc j, Y.baseEnd_fst,
    ← Category.assoc j, ← Category.assoc G, hG, Category.assoc]
  rfl

variable [IsClosedImmersion j] [IsDomain O] [IsDiscreteValuationRing O] [Finite (ResidueField O)]
  {v : Place K} {r : ℕ} {z : Spec (CommRingCat.of O) ⟶ X} {y : X}

/-- The singleton special fibre descends to an invariant closed subscheme,
without any divisibility restriction on the return exponent. -/
lemma slice_preimage_singleton_prime_return
    (hv : g (closedPoint O) = ⟨v.asIdeal, inferInstance⟩)
    (hf : f ≫ j = j ≫ Y.baseEnd g (primeId v ^ r))
    (hz : z ≫ j ≫ pullback.snd Y.π g = 𝟙 _) (hzf : z ≫ f = z) (hy : z (closedPoint O) = y) :
    f ⁻¹' {y} = {y} := by
  have hy' : pullback.snd Y.π g (j y) = closedPoint O := by
    rw [← hy]
    exact congrArg (fun b : Spec (CommRingCat.of O) ⟶ Spec (CommRingCat.of O) => b (closedPoint O)) hz
  have hfy : f y = y := by
    rw [← hy]
    exact congrArg (fun b : Spec (CommRingCat.of O) ⟶ X => b (closedPoint O)) hzf
  have he (x : X) : Y.baseEnd g (primeId v ^ r) (j x) = j (f x) :=
    congrArg (fun b : X ⟶ pullback Y.π g => b x) hf.symm
  have hs := Model.preimage_singleton_prime_return hv hy' ((he y).trans (congrArg j hfy))
  ext x
  change f x = y ↔ x = y
  refine ⟨fun hx => j.isClosedEmbedding.injective ?_, fun h => h ▸ hfy⟩
  change j x ∈ ({j y} : Set ↥(pullback Y.π g))
  rw [← hs]
  exact (he x).trans (congrArg j hx)

variable [IsProper Y.π] [Algebra O F]

omit [IsDomain O] [IsDiscreteValuationRing O] [Finite (ResidueField O)] [IsClosedImmersion j] in
private lemma finiteOrbit_of_slice_inverse (hr : 0 < r)
    (hf : f ≫ j = j ≫ Y.baseEnd g (primeId v ^ r)) (hzf : z ≫ f = z)
    (hG : G ≫ j ≫ pullback.fst Y.π g = sp e ≫ P.val)
    (hGf : G ≫ f = sp (algebraMap O F) ≫ z) :
    (Set.range fun c => Y.act c P).Finite := by
  have := Flat.epi_of_flat_of_surjective (sp e)
  have he : (G ≫ f) ≫ f = G ≫ f := by rw [hGf, Category.assoc, hzf]
  have hroot : Y.act (primeId v ^ r) (Y.act (primeId v ^ r) P) = Y.act (primeId v ^ r) P := by
    apply Subtype.ext
    apply (cancel_epi (sp e)).mp
    rw [← slice_act (slice_act hG hf) hf, he, slice_act hG hf]
  apply finiteOrbit_of_act Y (a := primeId v ^ r)
  refine (Y.finite_return_points v hr).subset ?_
  rintro _ ⟨c, rfl⟩
  exact (Y.act_comm _ _ _).trans (congrArg (Y.act c) hroot)

variable [IsPrecomplete (maximalIdeal O) O] [IsFractionRing O F]
  [IsReduced X] [IsDominant f] {u : IdeleGroup K} {U : Level K → (X ⟶ X)}
  (hv : g (closedPoint O) = ⟨v.asIdeal, inferInstance⟩) (hr : 0 < r)
  (M : MovingIdeals u) (hf : f ≫ j = j ≫ Y.baseEnd g (primeId v ^ r))
  (hU : ∀ᶠ m in atTop, U m ≫ j = j ≫ Y.baseEnd g (M.a m))
  (hz : z ≫ j ≫ pullback.snd Y.π g = 𝟙 _) (hzf : z ≫ f = z) (hy : z (closedPoint O) = y)
  (hUy : ∀ m, U m y = y)
  (h : JetsTendstoId (sectionPrime z y hy) atTop (fun m => loop (U m) y (hUy m)))
  (hG : G ≫ j ≫ pullback.fst Y.π g = sp e ≫ P.val)
include hv hr M hf hU hz hzf hy hUy h hG

/-- A field-valued inverse point lifted to the slice is eventually fixed. The
positive return alone forces finite orbit of the projection. Thus a failure
would give a recurring image, also recurring upstairs since the base is fixed. -/
theorem eventually_act_of_jets_on_slice_inverse (hGf : G ≫ f = sp (algebraMap O F) ≫ z) :
    ∀ᶠ n in atTop, Y.act (M.a n) P = P := by
  have := isFinite_prime_return hv hf
  have := LocallyOfFiniteType.isLocallyNoetherian (j ≫ pullback.snd Y.π g)
  have hs := slice_preimage_singleton_prime_return hv hf hz hzf hy
  have hfin := finiteOrbit_of_slice_inverse hr hf hzf hG hGf
  by_contra hn
  have hbad : ∃ᶠ n in atTop, ∃ B ∈ Set.range (fun c => Y.act c P), Y.act (M.a n) P = B ∧ B ≠ P :=
    (not_eventually.mp hn).mono fun n hne => ⟨_, ⟨M.a n, rfl⟩, rfl, hne⟩
  obtain ⟨B, _, hB⟩ := hfin.frequently_exists.mp hbad
  obtain ⟨k, ⟨hk, hne⟩, hUk⟩ := (hB.and_eventually hU).exists
  have he : G ≫ U k = G := by
    refine eq_of_jets_on_inverse (slice_over hf) hs hz hzf hy hUy h (IsFractionRing.injective O F)
      (n := 1) (by rw [pow_one]; exact hGf) ((hB.and_eventually hU).mono fun m hm => ?_)
    apply (cancel_mono j).mp
    apply pullback.hom_ext
    · rw [Category.assoc (G ≫ _), Category.assoc (G ≫ _), slice_act hG hm.2,
        slice_act hG hUk, hm.1.1, hk]
    · simp only [Category.assoc, slice_over hm.2, slice_over hUk]
  have := Flat.epi_of_flat_of_surjective (sp e)
  apply hne
  apply Subtype.ext
  apply (cancel_epi (sp e)).mp
  rw [← hk, ← slice_act hG hUk, he, hG]

/-- It suffices to check the inverse equation on the projected model points
and to give a lift over the specified generic base point. -/
theorem eventually_act_of_jets_on_slice_inverse_of_act
    (hGo : G ≫ j ≫ pullback.snd Y.π g = sp (algebraMap O F)) {Z : Y.Pt D}
    (hzZ : sp (algebraMap O F) ≫ z ≫ j ≫ pullback.fst Y.π g = sp e ≫ Z.val)
    (hP : Y.act (primeId v ^ r) P = Z) : ∀ᶠ n in atTop, Y.act (M.a n) P = P := by
  refine eventually_act_of_jets_on_slice_inverse hv hr M hf hU hz hzf hy hUy h hG ?_
  apply (cancel_mono j).mp
  apply pullback.hom_ext
  · rw [Category.assoc (G ≫ _), slice_act hG hf, hP, Category.assoc (sp _ ≫ _),
      Category.assoc, hzZ]
  · simp only [Category.assoc, slice_over hf, hGo, hz, Category.comp_id]

#print axioms slice_preimage_singleton_prime_return
#print axioms eventually_act_of_jets_on_slice_inverse
#print axioms eventually_act_of_jets_on_slice_inverse_of_act
end TorsionFields.Geometry.Disk
