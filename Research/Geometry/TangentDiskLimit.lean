import Research.Geometry.TangentDiskBase
import Research.Geometry.JetEigenLimitComparison

/-! Convergence of an actual tangent eigencharacter at a chosen prolongation.
The generic section may be smooth even when the special fiber is singular.
All coefficient maps here go *into* the local field. -/
noncomputable section
namespace TorsionFields.Geometry.Model.Vector
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter NumberField IsLocalRing
open ReturnComparison Disk Rigidity.InverseSpectrum
open scoped Topology

lemma _root_.TorsionFields.Geometry.Disk.fixed_reduction {A : Type} [CommRing A] [IsLocalRing A]
    {X : Scheme.{0}} {z : Spec (CommRingCat.of A) ⟶ X} {y : X} {f : X ⟶ X}
    (h : z ≫ f = z) (hy : z (closedPoint A) = y) : f y = y := by
  rw [← hy]
  exact congrArg (fun s : Spec (CommRingCat.of A) ⟶ X => s (closedPoint A)) h

variable {K D : Type} [Field K] [NumberField K] [Field D] [Algebra K D]
  {Y : Model K} {P : Y.Pt D} {χ : IdealCharacter K D} (V : Y.Vector P)
  {X : Scheme.{0}} {y : X} {v : Place K} {r d : ℕ} {u : IdeleGroup K}

section Local
variable {O F : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Field F] [Algebra O F] [IsFractionRing O F] (e : D →+* F)
  {g : Spec (CommRingCat.of O) ⟶ Base K} {j : X ⟶ pullback Y.π g}
  {z : Spec (CommRingCat.of O) ⟶ X} {T : Spec (CommRingCat.of (DualNumber F)) ⟶ X}

/-- The order-two consequence for a tangent eigenvector of an arbitrary family
of restrictions of ideal operators. No integrality of the vector is assumed. -/
theorem eigen_congruent_of_jets [IsLocallyNoetherian X] [Mono j]
    (hn : V.Nonzero) (hχ : V.Eigen χ)
    (hz : z ≫ j ≫ pullback.snd Y.π g = 𝟙 _) (hy : z (closedPoint O) = y)
    (hT : T ≫ j ≫ pullback.fst Y.π g = V.extendMap e)
    (ho : T ≫ j ≫ pullback.snd Y.π g = sp (Dual.base F) ≫ sp (algebraMap O F))
    (ht : sp (Dual.reduce F) ≫ T = sp (algebraMap O F) ≫ z)
    {ι : Type*} {l : Filter ι} {U : ι → (X ⟶ X)} {a : ι → Id K}
    (ha : ∀ᶠ i in l, a i ∈ χ.domain)
    (hU : ∀ᶠ i in l, U i ≫ j = j ≫ Y.baseEnd g (a i)) (hUy : ∀ i, U i y = y)
    (hj : JetsTendstoId (sectionPrime z y hy) l (fun i => loop (U i) y (hUy i)))
    (b : O) (hb : b ≠ 0) :
    ∀ᶠ i in l, ∃ c : O, e (χ.value (a i)) - 1 = algebraMap O F b * algebraMap O F c := by
  let : Algebra O (X.presheaf.stalk y) := (stalkBase (j ≫ pullback.snd Y.π g) y).toAlgebra
  refine Disk.eigen_congruent_of_jets (sectionEval z y hy) rfl (tangentEval ht hy)
    (tangentEval_reduce ht hy) (RingHom.ext (sectionEval_stalkBase hz hy))
    (tangentEval_stalkBase ht hy ho) (tangentEval_nonzero ht hy (V.tangent_nonzero e hn hT))
    hj ?_ b hb
  filter_upwards [ha, hU] with i hi hiU
  exact V.tangentEval_eigen e hχ hT ho ht hy (a i) hi hiU (hUy i)

variable [IsClosedImmersion j]

/-- Extend late restrictions to a family fixing the special point at every index.
The return identity on the generic section forces the integral identity. -/
private lemma choose_returns (hχ : V.Eigen χ) (hz : z ≫ j ≫ pullback.snd Y.π g = 𝟙 _)
    (hP : sp (algebraMap O F) ≫ z ≫ j ≫ pullback.fst Y.π g = sp e ≫ P.val)
    (hy : z (closedPoint O) = y) (M : MovingIdeals u)
    (ha : ∀ᶠ m in atTop, M.a m ∈ χ.domain)
    (hU : ∀ᶠ m in atTop, ∃ U : X ⟶ X, U ≫ j = j ≫ Y.baseEnd g (M.a m)) :
    ∃ U : Level K → (X ⟶ X), (∀ m, U m y = y) ∧
      ∀ᶠ m in atTop, U m ≫ j = j ≫ Y.baseEnd g (M.a m) := by
  classical
  let good (m : Level K) := M.a m ∈ χ.domain ∧ ∃ U : X ⟶ X, U ≫ j = j ≫ Y.baseEnd g (M.a m)
  have hex (m : Level K) : ∃ U : X ⟶ X, U y = y ∧ (good m → U ≫ j = j ≫ Y.baseEnd g (M.a m)) := by
    by_cases h : good m
    · obtain ⟨U, hU⟩ := h.2
      have hret := section_fixed_of_act hz hP hU (hχ.fixes V (M.a m) h.1)
      exact ⟨U, fixed_reduction hret hy, fun _ => hU⟩
    · exact ⟨𝟙 _, rfl, fun hm => (h hm).elim⟩
  choose U hu hcomp using hex
  exact ⟨U, hu, (ha.and hU).mono hcomp⟩

variable [IsProper Y.π] [Algebra K ℂ] [IsReduced X] {f : X ⟶ X} [IsDominant f]

/-- Congruences at a complete DVR follow from fixation of the global finite-orbit
field. The only late return hypotheses are membership in the character domain
and preservation of the closed model. -/
theorem eigen_congruent_of_fixing_finiteField [IsPrecomplete (maximalIdeal O) O]
    (hn : V.Nonzero) (hχ : V.Eigen χ) (M : MovingIdeals u) (hfix : Fixes (recK K u) Y.finiteField)
    (ha : ∀ᶠ m in atTop, M.a m ∈ χ.domain)
    (hv : g (closedPoint O) = ⟨v.asIdeal, inferInstance⟩)
    (hcard : Nat.card (ResidueField O) = norm v ^ d) (hdiv : d ∣ r) (hr : 0 < r)
    (hf : f ≫ j = j ≫ Y.baseEnd g (primeId v ^ r))
    (hU : ∀ᶠ m in atTop, ∃ U : X ⟶ X, U ≫ j = j ≫ Y.baseEnd g (M.a m))
    (hz : z ≫ j ≫ pullback.snd Y.π g = 𝟙 _) (hzf : z ≫ f = z)
    (hT : T ≫ j ≫ pullback.fst Y.π g = V.extendMap e)
    (ho : T ≫ j ≫ pullback.snd Y.π g = sp (Dual.base F) ≫ sp (algebraMap O F))
    (ht : sp (Dual.reduce F) ≫ T = sp (algebraMap O F) ≫ z)
    (hy : z (closedPoint O) = y)
    (he : EtaleAt (loop f y (fixed_reduction hzf hy)) (sectionPrime z y hy))
    (hd : IsDomain (AdicCompletion (maximalIdeal (Localization.AtPrime (sectionPrime z y hy).asIdeal))
      (Localization.AtPrime (sectionPrime z y hy).asIdeal)))
    (b : O) (hb : b ≠ 0) :
    ∀ᶠ m in atTop, ∃ c : O, e (χ.value (M.a m)) - 1 = algebraMap O F b * algebraMap O F c := by
  have hP : sp (algebraMap O F) ≫ z ≫ j ≫ pullback.fst Y.π g = sp e ≫ P.val := by
    rw [← Category.assoc, ← ht, Category.assoc, hT, extendMap_atPoint]
  let : Algebra K F := (e.comp (algebraMap K D)).toAlgebra
  have hg : sp (algebraMap O F) ≫ g = genericMap K F := by
    have h : sp (algebraMap O F) ≫ g = sp e ≫ genericMap K D := by
      rw [← P.property, ← Category.assoc (sp e), ← hP, Category.assoc, Category.assoc,
        Category.assoc, pullback.condition, ← Category.assoc j, ← Category.assoc z, hz,
        Category.id_comp]
    rw [h, genericMap, genericMap]
    exact (sp_comp _ _).symm
  have : Finite (ResidueField O) := Nat.finite_of_card_ne_zero (by
    rw [hcard]
    exact pow_ne_zero _ (Nat.card_pos.ne'))
  obtain ⟨p, hp⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨U, hUy, hU'⟩ := V.choose_returns e hχ hz hP hy M ha hU
  have := LocallyOfFiniteType.isLocallyNoetherian (j ≫ pullback.snd Y.π g)
  exact V.eigen_congruent_of_jets e hn hχ hz hy hT ho ht ha hU' hUy
    (jets_of_fixing_finiteField F hg hv hp.maximalIdeal_eq hp.ne_zero hcard hdiv hr M hfix
      hf hU' hz hzf hy (fixed_reduction hzf hy) hUy he hd) b hb

end Local

section Completion
variable {L : Type} [Field L] [NumberField L] (w : Place L) [IsProper Y.π] [Algebra K ℂ]
local notation "F" => w.adicCompletion L
local notation "O" => (w.adicCompletionIntegers L : Type)
variable (e : D →+* w.adicCompletion L)
  {g : Spec (CommRingCat.of (w.adicCompletionIntegers L)) ⟶ Base K}

/-- Convergence in a genuine completion, for any coefficient embedding and
any closed component carrying the vector. -/
theorem tendsto_eigen_of_fixing_finiteField [IsReduced X]
    {j : X ⟶ pullback Y.π g} [IsClosedImmersion j] {f : X ⟶ X} [IsDominant f]
    {z : Spec (CommRingCat.of O) ⟶ X} {T : Spec (CommRingCat.of (DualNumber F)) ⟶ X}
    (hn : V.Nonzero) (hχ : V.Eigen χ) (M : MovingIdeals u) (hfix : Fixes (recK K u) Y.finiteField)
    (ha : ∀ᶠ m in atTop, M.a m ∈ χ.domain)
    (hv : g (closedPoint O) = ⟨v.asIdeal, inferInstance⟩)
    (hcard : Nat.card (ResidueField O) = norm v ^ d) (hdiv : d ∣ r) (hr : 0 < r)
    (hf : f ≫ j = j ≫ Y.baseEnd g (primeId v ^ r))
    (hU : ∀ᶠ m in atTop, ∃ U : X ⟶ X, U ≫ j = j ≫ Y.baseEnd g (M.a m))
    (hz : z ≫ j ≫ pullback.snd Y.π g = 𝟙 _) (hzf : z ≫ f = z)
    (hT : T ≫ j ≫ pullback.fst Y.π g = V.extendMap e)
    (ho : T ≫ j ≫ pullback.snd Y.π g = sp (Dual.base F) ≫ sp (algebraMap O F))
    (ht : sp (Dual.reduce F) ≫ T = sp (algebraMap O F) ≫ z)
    (hy : z (closedPoint O) = y)
    (he : EtaleAt (loop f y (fixed_reduction hzf hy)) (sectionPrime z y hy))
    (hd : IsDomain (AdicCompletion (maximalIdeal (Localization.AtPrime (sectionPrime z y hy).asIdeal))
      (Localization.AtPrime (sectionPrime z y hy).asIdeal))) :
    Tendsto (fun m : Level K => e (χ.value (M.a m))) atTop (𝓝 (1 : F)) := by
  have := adicCompletionIntegers_complete w
  exact tendsto_of_integral_congruent w (V.eigen_congruent_of_fixing_finiteField e hn hχ M hfix ha
    hv hcard hdiv hr hf hU hz hzf hT ho ht hy he hd)

/-- On the full pullback both the tangent and all the late restrictions are
automatic. The fraction field need not be embedded back into a universal domain. -/
theorem tendsto_eigen_on_pullback [IsReduced (pullback Y.π g)]
    [IsDominant (Y.baseEnd g (primeId v ^ r))]
    {z : Spec (CommRingCat.of O) ⟶ pullback Y.π g} {x : ↥(pullback Y.π g)}
    (hn : V.Nonzero) (hχ : V.Eigen χ) (M : MovingIdeals u) (hfix : Fixes (recK K u) Y.finiteField)
    (ha : ∀ᶠ m in atTop, M.a m ∈ χ.domain)
    (hv : g (closedPoint O) = ⟨v.asIdeal, inferInstance⟩)
    (hcard : Nat.card (ResidueField O) = norm v ^ d) (hdiv : d ∣ r) (hr : 0 < r)
    (hz : z ≫ pullback.snd Y.π g = 𝟙 _) (hzf : z ≫ Y.baseEnd g (primeId v ^ r) = z)
    (hP : sp (algebraMap O F) ≫ z ≫ pullback.fst Y.π g = sp e ≫ P.val)
    (hx : z (closedPoint O) = x)
    (he : EtaleAt (loop (Y.baseEnd g (primeId v ^ r)) x (fixed_reduction hzf hx))
      (sectionPrime z x hx))
    (hd : IsDomain (AdicCompletion (maximalIdeal (Localization.AtPrime (sectionPrime z x hx).asIdeal))
      (Localization.AtPrime (sectionPrime z x hx).asIdeal))) :
    Tendsto (fun m : Level K => e (χ.value (M.a m))) atTop (𝓝 (1 : F)) := by
  obtain ⟨T, hT, ho, ht⟩ := V.exists_pullback_tangent e hz hP
  refine V.tendsto_eigen_of_fixing_finiteField w e (j := 𝟙 (pullback Y.π g)) (T := T)
    hn hχ M hfix ha hv hcard hdiv hr ?_ ?_ ?_ hzf ?_ ?_ ht hx he hd
  · rw [Category.id_comp, Category.comp_id]
  · exact Eventually.of_forall fun m => ⟨Y.baseEnd g (M.a m), by rw [Category.id_comp, Category.comp_id]⟩
  · rwa [Category.id_comp]
  · rwa [Category.id_comp]
  · rwa [Category.id_comp]

end Completion

#print axioms eigen_congruent_of_jets
#print axioms eigen_congruent_of_fixing_finiteField
#print axioms tendsto_eigen_of_fixing_finiteField
#print axioms tendsto_eigen_on_pullback
end TorsionFields.Geometry.Model.Vector
