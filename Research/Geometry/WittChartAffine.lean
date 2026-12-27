import Research.Geometry.DiskChartPoint
import Mathlib.RingTheory.Kaehler.TensorProduct

/-! Pullback of affine functions to the stalk of a point after base change. -/
noncomputable section
namespace TorsionFields.Geometry.Disk
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing ReturnComparison
open TensorProduct

variable {R O A J : Type} [CommRing R] [CommRing O] [CommRing A]
  {X S : Scheme.{0}} {W : X.Opens}

/-- Restrict an affine function, then pull the germ back along `j`. -/
def affineGerm (j : S ⟶ X) {y : S} (hy : j y ∈ W) : Γ(X, W) →+* S.presheaf.stalk y :=
  (j.stalkMap y).hom.comp (X.presheaf.germ W (j y) hy).hom

lemma sp_affineGerm (j : S ⟶ X) (hW : IsAffineOpen W) {y : S} (hy : j y ∈ W) :
    sp (affineGerm j hy) ≫ hW.fromSpec = S.fromSpecStalk y ≫ j := by
  rw [affineGerm, sp_comp, Category.assoc]
  change Spec.map (j.stalkMap y) ≫ hW.fromSpecStalk hy = _
  rw [hW.fromSpecStalk_eq_fromSpecStalk, Scheme.SpecMap_stalkMap_fromSpecStalk]

/-- The factorization of the stalk spectrum through an affine open induces
a localization, with no hypothesis of noetherianity. -/
private theorem localization_of_open_spec (k : Spec (.of A) ⟶ S) [IsOpenImmersion k]
    {y : S} (hy : y ∈ Set.range k) :
    ∃ (q : PrimeSpectrum A) (l : A →+* S.presheaf.stalk y),
      sp l ≫ k = S.fromSpecStalk y ∧
      letI := l.toAlgebra
      IsLocalization.AtPrime (S.presheaf.stalk y) q.asIdeal := by
  obtain ⟨q, rfl⟩ := hy
  have : q.asIdeal.IsPrime := q.isPrime
  let e := (Spec.stalkIso (.of A) q).symm ≪≫ (asIso (k.stalkMap q)).symm
  let l := e.hom.hom.comp (algebraMap A (Localization.AtPrime q.asIdeal))
  refine ⟨q, l, ?_, ?_⟩
  · have hl : CommRingCat.ofHom l ≫ k.stalkMap q =
        (Scheme.ΓSpecIso (.of A)).inv ≫ (Spec (.of A)).presheaf.germ ⊤ q trivial := by
      change (CommRingCat.ofHom (algebraMap A _) ≫ (Spec.stalkIso (.of A) q).inv ≫
        inv (k.stalkMap q)) ≫ k.stalkMap q = _
      rw [Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
      exact Spec.algebraMap_stalkIso_inv (R := .of A) q
    apply (cancel_epi (Spec.map (k.stalkMap q))).mp
    rw [← Category.assoc, sp, ← Spec.map_comp, hl, ← Spec.fromSpecStalk_eq,
      Scheme.SpecMap_stalkMap_fromSpecStalk]
  · let := l.toAlgebra
    exact IsLocalization.isLocalization_of_algEquiv q.asIdeal.primeCompl
      (AlgEquiv.ofRingEquiv (f := e.commRingCatIsoToRingEquiv) (fun _ => rfl))

variable {π : X ⟶ Spec (.of R)} {i : R →+* O} {y : ↥(pullback π (sp i))}
local notation "j₁" => pullback.fst π (sp i)
local notation "π₁" => pullback.snd π (sp i)

/-- The Taylor expansion of a function from the original affine open, in a
chart on the base change. -/
def Chart.affineTaylor (C : Chart π₁ y J) (hy : j₁ y ∈ W) : Γ(X, W) →+* MvPowerSeries J O :=
  C.ringEquiv.toRingHom.comp ((algebraMap _ _).comp (affineGerm j₁ hy))

variable [Algebra R Γ(X, W)]

lemma affineGerm_base (hW : IsAffineOpen W)
    (hA : algebraMap R Γ(X, W) = (Spec.preimage (hW.fromSpec ≫ π)).hom) (hy : j₁ y ∈ W) :
    (affineGerm j₁ hy).comp (algebraMap R Γ(X, W)) = (stalkBase π₁ y).comp i := by
  have he : sp (algebraMap R Γ(X, W)) = hW.fromSpec ≫ π := by
    rw [hA]
    exact Spec.map_preimage _
  apply sp_inj
  rw [sp_comp, sp_comp, he, ← Category.assoc, sp_affineGerm, Category.assoc, pullback.condition,
    sp_stalkBase, Category.assoc]

theorem Chart.affineTaylor_base (C : Chart π₁ y J) (hW : IsAffineOpen W)
    (hA : algebraMap R Γ(X, W) = (Spec.preimage (hW.fromSpec ≫ π)).hom) (hy : j₁ y ∈ W) :
    (C.affineTaylor hy).comp (algebraMap R Γ(X, W)) = MvPowerSeries.C.comp i := by
  rw [affineTaylor, RingHom.comp_assoc, RingHom.comp_assoc, affineGerm_base hW hA]
  exact RingHom.ext fun a => C.apply_base (i a)

def Chart.affineTaylorAlgHom (C : Chart π₁ y J) (hW : IsAffineOpen W)
    (hA : algebraMap R Γ(X, W) = (Spec.preimage (hW.fromSpec ≫ π)).hom) (hy : j₁ y ∈ W) :
    letI := i.toAlgebra
    Γ(X, W) →ₐ[R] MvPowerSeries J O := by
  let := i.toAlgebra
  refine ⟨C.affineTaylor hy, fun r => ?_⟩
  rw [MvPowerSeries.algebraMap_apply]
  exact RingHom.congr_fun (C.affineTaylor_base hW hA hy) r

/-- Over `W` the pullback is the spectrum of `O ⊗[R] Γ(X,W)`. The two
algebra maps to the localization are precisely the scheme-theoretic ones. -/
theorem exists_affineGermLocalization (hW : IsAffineOpen W)
    (hA : algebraMap R Γ(X, W) = (Spec.preimage (hW.fromSpec ≫ π)).hom) (hy : j₁ y ∈ W) :
    letI := i.toAlgebra
    let B := O ⊗[R] Γ(X, W)
    ∃ (q : PrimeSpectrum B) (l : B →+* (pullback π (sp i)).presheaf.stalk y),
      l.comp (algebraMap O B) = stalkBase π₁ y ∧
      l.comp (Algebra.TensorProduct.includeRight (R := R) (A := O) (B := Γ(X, W))).toRingHom =
        affineGerm j₁ hy ∧
      letI := l.toAlgebra
      IsLocalization.AtPrime ((pullback π (sp i)).presheaf.stalk y) q.asIdeal := by
  let := i.toAlgebra
  let B := O ⊗[R] Γ(X, W)
  let r : Γ(X, W) →+* B := Algebra.TensorProduct.includeRight.toRingHom
  let s := algebraMap O B
  have he : sp (algebraMap R Γ(X, W)) = hW.fromSpec ≫ π := by
    rw [hA]
    exact Spec.map_preimage _
  have sq : IsPullback (sp r) (sp s) (hW.fromSpec ≫ π) (sp i) := by
    rw [← he]
    exact (isPullback_SpecMap_of_isPushout _ _ _ _
      (CommRingCat.isPushout_tensorProduct R O Γ(X, W))).flip
  let k := pullback.lift (sp r ≫ hW.fromSpec) (sp s) ((Category.assoc ..).trans sq.w)
  have sk : IsPullback (sp r) k hW.fromSpec j₁ := by
    refine .of_bot ?_ (show sp r ≫ hW.fromSpec = k ≫ j₁ from (pullback.lift_fst ..).symm)
      (.of_hasPullback π (sp i))
    rw [show k ≫ π₁ = sp s from pullback.lift_snd ..]
    exact sq
  have : IsOpenImmersion k := IsOpenImmersion.of_isPullback sk inferInstance
  have hr : Set.range k = j₁ ⁻¹' Set.range hW.fromSpec := by
    simpa only [Set.preimage_univ, Set.image_univ] using!
      Scheme.image_preimage_eq_of_isPullback sk Set.univ
  obtain ⟨q, l, hl, hloc⟩ := localization_of_open_spec k (y := y) (hr.ge (hW.range_fromSpec.ge hy))
  refine ⟨q, l, ?_, ?_, hloc⟩
  · apply sp_inj
    rw [sp_comp, sp_stalkBase, ← hl, Category.assoc]
    exact congrArg (sp l ≫ ·) (pullback.lift_snd ..).symm
  · apply sp_inj
    rw [← cancel_mono hW.fromSpec, sp_comp, Category.assoc, sp_affineGerm, sk.w,
      ← Category.assoc, hl]

#print axioms Chart.affineTaylor_base
#print axioms Chart.affineTaylorAlgHom
#print axioms exists_affineGermLocalization
end TorsionFields.Geometry.Disk
