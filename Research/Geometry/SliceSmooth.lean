import Research.Geometry.LowerEigenLimitSmooth
import Research.Geometry.JetRestrictionBase

/-! Smoothness and étaleness at the horizontal point of a valuation-ring section.
Neither condition is imposed at the reduction of the section. -/
noncomputable section
namespace TorsionFields.Geometry.Disk
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
open ReturnComparison Rigidity.InverseSpectrum

variable {X : Scheme.{0}} {f : X ⟶ X}

section Generization

/-- At a fixed point in the étale open the loop is formally étale. -/
private lemma formallyEtale_loop_of_open {x : X} (hx : f x = x)
    (he : ∃ U : X.Opens, x ∈ U ∧ Etale (U.ι ≫ f)) : (loop f x hx).FormallyEtale := by
  obtain ⟨U, hU, h⟩ := he
  let t : ↥(U.toScheme) := ⟨x, hU⟩
  have := (IsOpenImmersion.iff_isIso_stalkMap (f := U.ι)).mp inferInstance |>.2 t
  let i := X.presheaf.stalkCongr (show Inseparable x (f x) from congrArg nhds hx.symm)
  let := (loop f x hx).toAlgebra
  apply Algebra.FormallyEtale.iff_formallyUnramified_and_formallySmooth.mpr
  constructor
  · have h' := FormallyUnramified.stalkMap (U.ι ≫ f) t
    rw [Scheme.Hom.stalkMap_comp] at h'
    exact (RingHom.FormallyUnramified.respectsIso.cancel_left_isIso i.hom (f.stalkMap x)).mpr
      ((RingHom.FormallyUnramified.respectsIso.cancel_right_isIso (f.stalkMap (U.ι t))
        (U.ι.stalkMap t)).mp h')
  · have h' : ((U.ι ≫ f).stalkMap t).hom.FormallySmooth := by
      rw [← Scheme.Hom.mem_smoothLocus, Scheme.Hom.smoothLocus_eq_top]
      trivial
    rw [Scheme.Hom.stalkMap_comp] at h'
    exact (RingHom.FormallySmooth.respectsIso.cancel_left_isIso i.hom (f.stalkMap x)).mpr
      ((RingHom.FormallySmooth.respectsIso.cancel_right_isIso (f.stalkMap (U.ι t))
        (U.ι.stalkMap t)).mp h')

variable {y : X} (q : PrimeSpectrum (X.presheaf.stalk y))
local notation "R" => X.presheaf.stalk y
local notation "L" => Localization.AtPrime q.asIdeal

private lemma specializes_stalk : X.fromSpecStalk y q ⤳ y :=
  ((specializes_closedPoint q).map (X.fromSpecStalk y).continuous).trans
    (specializes_of_eq Scheme.fromSpecStalk_closedPoint)

/-- Localizing the loop at a fixed generization gives its own loop. -/
private lemma etaleAt_loop_of_generization (hy : f y = y)
    (hq : PrimeSpectrum.comap (loop f y hy) q = q) {x : X} (hx : f x = x)
    (he : X.fromSpecStalk y q = x) (h : (loop f x hx).FormallyEtale) :
    EtaleAt (loop f y hy) q := by
  have hxy : (𝟙 X) x ⤳ y := he ▸ specializes_stalk q
  let B := X.presheaf.stalk x
  let T := stalkRestriction (𝟙 X) hxy
  let := T.toAlgebra
  have : IsLocalization.AtPrime B q.asIdeal := stalkRestriction_isLocalization (𝟙 X) q hxy he
  let e := IsLocalization.algEquiv q.asIdeal.primeCompl L B
  have hT : sp T ≫ X.fromSpecStalk y = X.fromSpecStalk x :=
    (sp_stalkRestriction (𝟙 X) hxy).trans (Category.comp_id _)
  have hcomm : T.comp (loop f y hy) = (loop f x hx).comp T := by
    apply sp_inj
    rw [← cancel_mono (X.fromSpecStalk y), sp_comp, sp_comp, Category.assoc, loop_fromSpecStalk,
      ← Category.assoc, hT, Category.assoc, hT, loop_fromSpecStalk]
  have hq' : q.asIdeal = q.asIdeal.comap (loop f y hy) := congrArg PrimeSpectrum.asIdeal hq.symm
  let l := Localization.localRingHom q.asIdeal q.asIdeal (loop f y hy) hq'
  have hl : e.toRingEquiv.toRingHom.comp l = (loop f x hx).comp e.toRingEquiv.toRingHom := by
    apply IsLocalization.ringHom_ext q.asIdeal.primeCompl
    apply RingHom.ext
    intro r
    change e (Localization.localRingHom _ _ _ _ (algebraMap R L r)) =
      loop f x hx (e (algebraMap R L r))
    rw [Localization.localRingHom_to_map, e.commutes, e.commutes]
    exact RingHom.congr_fun hcomm r
  exact etaleAt_of_local_equiv q _ hq' e.toRingEquiv _ h (RingHom.congr_fun hl)

/-- An open chart through the point of `q` suffices to check the domain
condition on the completed localization at `q`. -/
private lemma completed_domain_of_open {S : Scheme.{0}} (i : S ⟶ X) [IsOpenImmersion i]
    {x : S} (he : X.fromSpecStalk y q = i x)
    (h : IsDomain (AdicCompletion (maximalIdeal (S.presheaf.stalk x)) (S.presheaf.stalk x))) :
    IsDomain (AdicCompletion (maximalIdeal L) L) := by
  have hxy : i x ⤳ y := he ▸ specializes_stalk q
  let := (stalkRestriction i hxy).toAlgebra
  have := stalkRestriction_isLocalization i q hxy he
  exact completed_domain_of_local_equiv
    (IsLocalization.algEquiv q.asIdeal.primeCompl L (S.presheaf.stalk x)).toRingEquiv h

end Generization

variable {O : Type} [CommRing O] [IsDomain O] {z : Spec (.of O) ⟶ X}
  {π : X ⟶ Spec (.of O)}

section Local
variable [IsLocalRing O]
local notation "y" => (z (closedPoint O))
local notation "q" => (sectionPrime z y rfl)

private lemma sectionPrime_generic_image : X.fromSpecStalk y q = z (⊥ : PrimeSpectrum O) :=
  congrArg (fun s : Spec (.of O) ⟶ X => s (⊥ : PrimeSpectrum O)) (sp_sectionEval (z := z) rfl)

/-- Étaleness on a neighborhood of the generic section gives the étaleness
hypothesis for jets, even over a singular special point. -/
theorem etaleAt_loop_of_etale_generic (hzf : z ≫ f = z)
    (hf : ∃ U : X.Opens, z (⊥ : PrimeSpectrum O) ∈ U ∧ Etale (U.ι ≫ f)) :
    EtaleAt (loop f y (fixed_reduction hzf rfl)) q := by
  have hx : f (z (⊥ : PrimeSpectrum O)) = z (⊥ : PrimeSpectrum O) :=
    congrArg (fun s : Spec (.of O) ⟶ X => s (⊥ : PrimeSpectrum O)) hzf
  exact etaleAt_loop_of_generization q _ (sectionPrime_fixed hzf rfl _) hx
    sectionPrime_generic_image (formallyEtale_loop_of_open hx hf)

end Local

variable [IsDiscreteValuationRing O]
local notation "q" => (sectionPrime z (z (closedPoint O)) rfl)
local notation "A" => (Localization.AtPrime (PrimeSpectrum.asIdeal q))

/-- Use a smooth chart over the fraction field, not a smooth chart at the
reduction. The generic fibre is open over a DVR. -/
theorem completed_domain_of_smooth_generic (F : Type) [Field F] [Algebra O F] [IsFractionRing O F]
    (hz : z ≫ π = 𝟙 _) (hs : ∃ U : X.Opens, z (⊥ : PrimeSpectrum O) ∈ U ∧ Smooth (U.ι ≫ π)) :
    IsDomain (AdicCompletion (maximalIdeal A) A) := by
  obtain ⟨U, hU, hsm⟩ := hs
  let j := sp (algebraMap O F)
  have : IsOpenImmersion j := New.WeakNeron.LocalPoints.isOpenImmersion_spMap_of_isDiscreteValuationRing O F
  have hj (x) : j x = (⊥ : PrimeSpectrum O) := by
    rw [Subsingleton.elim x (⊥ : PrimeSpectrum F)]
    exact PrimeSpectrum.ext ((RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective O F))
  have hr : Set.range (j ≫ z) ⊆ Set.range U.ι := by
    rw [U.range_ι]
    exact Set.range_subset_iff.mpr fun x => by rw [Scheme.Hom.comp_apply, hj]; exact hU
  let t := IsOpenImmersion.lift U.ι (j ≫ z) hr
  have ht : t ≫ U.ι = j ≫ z := IsOpenImmersion.lift_fac ..
  have h : t ≫ U.ι ≫ π = 𝟙 _ ≫ j := by
    rw [← Category.assoc, ht, Category.assoc, hz, Category.comp_id, Category.id_comp]
  let s := pullback.lift t (𝟙 _) h
  let m := pullback.snd (U.ι ≫ π) j
  let i := pullback.fst (U.ι ≫ π) j ≫ U.ι
  have hs : s ≫ m = 𝟙 _ := pullback.lift_snd ..
  have hi : s ≫ i = j ≫ z := by
    unfold i
    rw [← Category.assoc, show s ≫ pullback.fst (U.ι ≫ π) j = t from pullback.lift_fst .., ht]
  have he : X.fromSpecStalk (z (closedPoint O)) q = i (s (closedPoint F)) := by
    refine sectionPrime_generic_image.trans ?_
    exact (congrArg z (hj (closedPoint F)).symm).trans
      (congrArg (fun u : Spec (.of F) ⟶ X => u (closedPoint F)) hi.symm)
  have : IsAdicComplete (maximalIdeal F) F := by rw [maximalIdeal_eq_bot]; infer_instance
  have hreg : (m.stalkMap (s (closedPoint F))).hom.FormallySmooth := by
    rw [← Scheme.Hom.mem_smoothLocus, Scheme.Hom.smoothLocus_eq_top]
    trivial
  obtain ⟨_, φ, _, _⟩ := exists_smoothAt_chart hs rfl hreg
  have (J : Type) : IsDomain (MvPowerSeries J F) := NoZeroDivisors.to_isDomain _
  exact completed_domain_of_open q i he (φ.ringEquiv.injective.isDomain φ.ringEquiv)

#print axioms etaleAt_loop_of_etale_generic
#print axioms completed_domain_of_smooth_generic
end TorsionFields.Geometry.Disk
