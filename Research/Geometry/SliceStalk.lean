import Research.Geometry.ChartUnramified
import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-! Pullback between the localized stalks of two sections. Only the generic
point of the source section has to belong to the étale open. -/
noncomputable section
namespace TorsionFields.Geometry.Disk
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing ReturnComparison

variable {O : Type} [CommRing O] [IsLocalRing O] {X Z : Scheme.{0}}

/-- The stalk map at a special point can be localized at any generization
where the scheme morphism is unramified. -/
theorem stalkMap_localRingHom_formallyUnramified (h : X ⟶ Z) (y : X)
    (p : PrimeSpectrum (X.presheaf.stalk y)) {q : Ideal (Z.presheaf.stalk (h y))} [q.IsPrime]
    (hq : q = p.asIdeal.comap (h.stalkMap y).hom)
    (he : (h.stalkMap (X.fromSpecStalk y p)).hom.FormallyUnramified) :
    (Localization.localRingHom q p.asIdeal (h.stalkMap y).hom hq).FormallyUnramified := by
  subst q
  apply (stalkMap_sp_formallyUnramified_iff (h.stalkMap y).hom p).mp
  let t := Spec.map (h.stalkMap y)
  let x : ↥(Spec (X.presheaf.stalk y)) := p
  have ht : t ≫ Z.fromSpecStalk (h y) = X.fromSpecStalk y ≫ h :=
    Scheme.SpecMap_stalkMap_fromSpecStalk h
  suffices hh : ((t ≫ Z.fromSpecStalk (h y)).stalkMap x).hom.FormallyUnramified by
    rw [Scheme.Hom.stalkMap_comp] at hh
    exact RingHom.FormallyUnramified.of_comp (f := ((Z.fromSpecStalk (h y)).stalkMap (t x)).hom) hh
  rw [ht, Scheme.Hom.stalkMap_comp]
  exact he.comp (g := ((X.fromSpecStalk y).stalkMap x).hom)
    (.of_surjective ((X.fromSpecStalk y).stalkMap_surjective x))

section Sections
variable (h : X ⟶ Z) {z : Spec (.of O) ⟶ X} {y : X} (hy : z (closedPoint O) = y)

theorem sectionEval_stalkMap :
    (sectionEval z y hy).comp (h.stalkMap y).hom = sectionEval (z ≫ h) (h y) (congrArg h hy) := by
  apply sp_inj
  apply (cancel_mono (Z.fromSpecStalk (h y))).mp
  refine Eq.trans ?_ (sp_sectionEval (z := z ≫ h) (congrArg h hy)).symm
  rw [sp_comp, Category.assoc]
  change sp (sectionEval z y hy) ≫ Spec.map (h.stalkMap y) ≫ Z.fromSpecStalk (h y) = _
  rw [Scheme.SpecMap_stalkMap_fromSpecStalk, ← Category.assoc, sp_sectionEval]

variable [IsDomain O]

theorem sectionPrime_stalkMap :
    (sectionPrime (z ≫ h) (h y) (congrArg h hy)).asIdeal =
      (sectionPrime z y hy).asIdeal.comap (h.stalkMap y).hom := by
  change RingHom.ker (sectionEval (z ≫ h) (h y) (congrArg h hy)) = _
  rw [← sectionEval_stalkMap h hy]
  rfl

theorem fromSpecStalk_sectionPrime :
    X.fromSpecStalk y (sectionPrime z y hy) = z (⊥ : PrimeSpectrum O) :=
  congrArg (fun m : Spec (.of O) ⟶ X => m (⊥ : PrimeSpectrum O)) (sp_sectionEval hy)

/-- The contraction and localized map use the actual pullback on the closed
stalks, without choosing coordinates at either closed point. -/
theorem sectionPrime_localRingHom_formallyUnramified
    (he : (h.stalkMap (z (⊥ : PrimeSpectrum O))).hom.FormallyUnramified) :
    (Localization.localRingHom (sectionPrime (z ≫ h) (h y) (congrArg h hy)).asIdeal
      (sectionPrime z y hy).asIdeal (h.stalkMap y).hom
      (sectionPrime_stalkMap h hy)).FormallyUnramified := by
  apply stalkMap_localRingHom_formallyUnramified h y (sectionPrime z y hy)
  rw [fromSpecStalk_sectionPrime]
  exact he

theorem sectionPrime_localRingHom_of_etale {U : X.Opens} [Etale (U.ι ≫ h)]
    (hU : z (⊥ : PrimeSpectrum O) ∈ U) :
    (Localization.localRingHom (sectionPrime (z ≫ h) (h y) (congrArg h hy)).asIdeal
      (sectionPrime z y hy).asIdeal (h.stalkMap y).hom
      (sectionPrime_stalkMap h hy)).FormallyUnramified := by
  apply sectionPrime_localRingHom_formallyUnramified h hy
  let x : ↥(U.toScheme) := ⟨_, hU⟩
  have he := FormallyUnramified.stalkMap (U.ι ≫ h) x
  rw [Scheme.Hom.stalkMap_comp] at he
  have : IsIso (U.ι.stalkMap x) := (IsOpenImmersion.iff_isIso_stalkMap (f := U.ι)).mp inferInstance |>.2 x
  exact (RingHom.FormallyUnramified.respectsIso.cancel_right_isIso (h.stalkMap (U.ι x))
    (U.ι.stalkMap x)).mp he

end Sections

/-- The same test on an open of the original model, after an arbitrary change
of base. The section may meet the ramification locus at its closed point. -/
theorem sectionPrime_localRingHom_of_baseChange [IsDomain O] {S T : Scheme.{0}}
    {π : X ⟶ S} {ρ : Z ⟶ S} {g : T ⟶ S} (h : X ⟶ Z) (hO : pullback π g ⟶ pullback ρ g)
    (hover : h ≫ ρ = π) (hfst : hO ≫ pullback.fst ρ g = pullback.fst π g ≫ h)
    (hsnd : hO ≫ pullback.snd ρ g = pullback.snd π g)
    {z : Spec (.of O) ⟶ pullback π g} {y : ↥(pullback π g)} (hy : z (closedPoint O) = y)
    {U : X.Opens} [Etale (U.ι ≫ h)] (hU : pullback.fst π g (z (⊥ : PrimeSpectrum O)) ∈ U) :
    (Localization.localRingHom (sectionPrime (z ≫ hO) (hO y) (congrArg hO hy)).asIdeal
      (sectionPrime z y hy).asIdeal (hO.stalkMap y).hom
      (sectionPrime_stalkMap hO hy)).FormallyUnramified := by
  have sq : IsPullback (pullback.fst π g) hO h (pullback.fst ρ g) := by
    refine .of_bot ?_ hfst.symm (.of_hasPullback ρ g)
    rw [hsnd, hover]
    exact .of_hasPullback π g
  have : Etale (((pullback.fst π g) ⁻¹ᵁ U).ι ≫ hO) := MorphismProperty.of_isPullback
    (P := @Etale) ((isPullback_morphismRestrict (pullback.fst π g) U).paste_vert sq) inferInstance
  exact sectionPrime_localRingHom_of_etale hO hy (U := (pullback.fst π g) ⁻¹ᵁ U) hU

#print axioms stalkMap_localRingHom_formallyUnramified
#print axioms sectionEval_stalkMap
#print axioms sectionPrime_stalkMap
#print axioms sectionPrime_localRingHom_formallyUnramified
#print axioms sectionPrime_localRingHom_of_etale
#print axioms sectionPrime_localRingHom_of_baseChange
end TorsionFields.Geometry.Disk
