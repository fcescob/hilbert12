import Research.Geometry.SplitChartUnramified
import Research.Geometry.DiskChartPoint

/-! A return on the smooth generic locus induces a formally étale endomorphism
of the generic stalk, whose completion is a domain. Only the generic point of
the section is used here. -/
noncomputable section
namespace TorsionFields.Geometry
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
open Disk Rigidity.InverseSpectrum

namespace Disk
open KaehlerDifferential

private lemma formallyEtale_of_equal_rank (F : Type) [Field F] {A B : Type}
    [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B] [Algebra F A] [Algebra F B]
    [Algebra.EssFiniteType F A] [Algebra.EssFiniteType F B]
    [Algebra.FormallySmooth F A] [Algebra.FormallySmooth F B]
    (f : A →+* B) (hf : ∀ c, f (algebraMap F A c) = algebraMap F B c)
    (hu : f.FormallyUnramified) (hr : Module.finrank A Ω[A⁄F] = Module.finrank B Ω[B⁄F]) :
    f.FormallyEtale := by
  let := f.toAlgebra
  have : IsScalarTower F A B := .of_algebraMap_eq fun c => (hf c).symm
  have : Algebra.FormallyUnramified A B := hu
  have : Module.Free A Ω[A⁄F] := Module.free_of_flat_of_isLocalRing
  have : Module.Free B Ω[B⁄F] := Module.free_of_flat_of_isLocalRing
  apply formallyEtale_of_bijective_differentials F A B
  apply OrzechProperty.bijective_of_surjective_of_finrank_le
  · intro x
    exact (exact_mapBaseChange_map F A B x).mp (Subsingleton.elim _ _)
  · rw [Module.finrank_baseChange, hr]

private lemma equiv_formallyEtale {A B : Type} [CommRing A] [CommRing B] (e : A ≃+* B) :
    e.toRingHom.FormallyEtale := by
  let := e.toRingHom.toAlgebra
  exact Algebra.FormallyEtale.of_equiv
    (AlgEquiv.ofRingEquiv (R := A) (f := e) (fun _ => rfl))

private lemma etaleAt_iff_localized {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (q : PrimeSpectrum S) :
    EtaleAt f q ↔ ((algebraMap S (Localization.AtPrime q.asIdeal)).comp f).FormallyEtale := by
  let := f.toAlgebra
  rw [EtaleAt, Algebra.IsEtaleAt, ← RingHom.formallyEtale_algebraMap,
    IsScalarTower.algebraMap_eq R S (Localization.AtPrime q.asIdeal)]
  rfl

/-- Read formal étaleness at a prime on an isomorphic generic local ring. -/
lemma etaleAt_of_local_equiv {R B : Type} [CommRing R] [CommRing B] (q : PrimeSpectrum R)
    (f : R →+* R) (hq : q.asIdeal = q.asIdeal.comap f)
    (e : Localization.AtPrime q.asIdeal ≃+* B) (g : B →+* B) (hg : g.FormallyEtale)
    (h : ∀ t, e (Localization.localRingHom q.asIdeal q.asIdeal f hq t) = g (e t)) :
    EtaleAt f q := by
  let L := Localization.AtPrime q.asIdeal
  have he : (Localization.localRingHom q.asIdeal q.asIdeal f hq).FormallyEtale := by
    have heq : Localization.localRingHom q.asIdeal q.asIdeal f hq =
        e.symm.toRingHom.comp (g.comp e.toRingHom) := by
      apply RingHom.ext
      intro t
      exact (e.symm_apply_apply _).symm.trans (congrArg e.symm (h t))
    rw [heq]
    exact ((equiv_formallyEtale e).comp hg).comp (equiv_formallyEtale e.symm)
  have hl : (algebraMap R L).FormallyEtale :=
    RingHom.formallyEtale_algebraMap.mpr (.of_isLocalization q.asIdeal.primeCompl)
  have hh := hl.comp he
  have hcomp : (Localization.localRingHom q.asIdeal q.asIdeal f hq).comp (algebraMap R L) =
      (algebraMap R L).comp f := RingHom.ext (Localization.localRingHom_to_map _ _ f hq)
  rw [hcomp] at hh
  exact (etaleAt_iff_localized f q).mpr hh

/-- Inject the completion into that of an isomorphic local ring. -/
lemma completed_domain_of_local_equiv {A B : Type} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] (e : A ≃+* B)
    (hB : IsDomain (AdicCompletion (maximalIdeal B) B)) :
    IsDomain (AdicCompletion (maximalIdeal A) A) := by
  have := IsLocalHom.of_surjective e.toRingHom e.surjective
  have := IsLocalHom.of_surjective e.symm.toRingHom e.symm.surjective
  have h : (map e.symm.toRingHom).comp (map e.toRingHom) = RingHom.id _ := by
    have he : e.symm.toRingHom.comp e.toRingHom = RingHom.id _ := e.symm_comp
    simp only [← map_comp, he, map_id]
  have hi : Function.LeftInverse (map e.symm.toRingHom) (map e.toRingHom) := RingHom.congr_fun h
  exact hi.injective.isDomain (map e.toRingHom)

end Disk

namespace Model
variable {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F] {Y : Model K}
  {U : Y.X.Opens} {Z : Y.Pt F}

private lemma fst_geometricPoint (Z : Y.Pt F) :
    pullback.fst Y.π (genericMap K F) (Y.geometricPoint Z) = Y.tangentPoint Z :=
  congrArg (fun s : Spec (.of F) ⟶ Y.X => s (closedPoint F))
    (show Y.geometricSection Z ≫ pullback.fst Y.π (genericMap K F) = Z.val from pullback.lift_fst ..)

variable [Smooth (U.ι ≫ Y.π)]

/-- Smoothness near the original point can be tested after extension to any
field, even a completion of the coefficient field. -/
lemma geometricPoint_formallySmooth (hZ : Y.tangentPoint Z ∈ U) :
    ((pullback.snd Y.π (genericMap K F)).stalkMap (Y.geometricPoint Z)).hom.FormallySmooth := by
  let p := pullback.fst Y.π (genericMap K F)
  have hm : p (Y.geometricPoint Z) ∈ U := (fst_geometricPoint Z).symm ▸ hZ
  obtain ⟨x, hx⟩ := U.range_ι.ge hm
  obtain ⟨t, -, ht⟩ := Scheme.Pullback.exists_preimage_pullback (f := U.ι) (g := p) x _ hx
  have : Smooth (pullback.snd U.ι p ≫ pullback.snd Y.π (genericMap K F)) := by
    rw [← pullbackRightPullbackFstIso_hom_snd]
    infer_instance
  rw [← Scheme.Hom.mem_smoothLocus, ← ht, ← Scheme.Hom.mem_preimage,
    Scheme.Hom.preimage_smoothLocus_eq, Scheme.Hom.smoothLocus_eq_top]
  exact Set.mem_univ _

lemma geometricPoint_completed_domain (hZ : Y.tangentPoint Z ∈ U) :
    let B := (Y.geometricFiber F).presheaf.stalk (Y.geometricPoint Z)
    IsDomain (AdicCompletion (maximalIdeal B) B) := by
  have : IsAdicComplete (maximalIdeal F) F := by rw [maximalIdeal_eq_bot]; infer_instance
  have hz : Y.geometricSection Z ≫ pullback.snd Y.π (genericMap K F) = 𝟙 _ := pullback.lift_snd ..
  obtain ⟨_, φ, _, _⟩ := exists_smoothAt_chart hz rfl (geometricPoint_formallySmooth hZ)
  have (J : Type) : IsDomain (MvPowerSeries J F) := NoZeroDivisors.to_isDomain _
  exact φ.ringEquiv.injective.isDomain φ.ringEquiv

/-- Unramifiedness on the generic fibre pulls back to the geometric fibre;
the source and target differential ranks agree because the point is fixed. -/
lemma GenericEtaleOn.geometricLoop (he : Y.GenericEtaleOn U) (hZ : Y.tangentPoint Z ∈ U)
    {a : Id K} (ha : Y.act a Z = Z) (hx : Y.geometricEnd F a (Y.geometricPoint Z) = Y.geometricPoint Z) :
    (loop (Y.geometricEnd F a) (Y.geometricPoint Z) hx).FormallyEtale := by
  let x := Y.geometricPoint Z
  let π := pullback.snd Y.π (genericMap K F)
  let := (stalkBase π x).toAlgebra
  obtain ⟨hft, hs⟩ := stalkBase_essFiniteType_formallySmooth (geometricPoint_formallySmooth hZ)
  have : Algebra.EssFiniteType F ((Y.geometricFiber F).presheaf.stalk x) := hft
  have : Algebra.FormallySmooth F ((Y.geometricFiber F).presheaf.stalk x) := hs
  have : LocallyOfFiniteType (Y.ψ a ≫ Y.π) := by rw [Y.over]; infer_instance
  have := locallyOfFiniteType_of_comp (Y.ψ a) Y.π
  have hu : ((Y.geometricEnd F a).stalkMap x).hom.FormallyUnramified := by
    apply formallyUnramified_stalkMap_of_isPullback (Y.isPullback_baseEnd (genericMap K F) a)
    rw [show pullback.fst Y.π (genericMap K F) x = Y.tangentPoint Z from fst_geometricPoint Z]
    exact he.return_stalkMap hZ ⟨a, ha⟩
  refine Disk.formallyEtale_of_equal_rank F _ (loop_stalkBase (Y.baseEnd_snd _ _) hx) ?_ rfl
  let i := (Y.geometricFiber F).presheaf.stalkCongr
    (show Inseparable x (Y.geometricEnd F a x) from congrArg nhds hx.symm)
  exact (RingHom.FormallyUnramified.of_surjective (f := i.hom.hom)
    ((ConcreteCategory.isIso_iff_bijective i.hom).mp inferInstance).surjective).comp hu

end Model

#print axioms Disk.etaleAt_of_local_equiv
#print axioms Disk.completed_domain_of_local_equiv
#print axioms Model.geometricPoint_completed_domain
#print axioms Model.GenericEtaleOn.geometricLoop
end TorsionFields.Geometry
