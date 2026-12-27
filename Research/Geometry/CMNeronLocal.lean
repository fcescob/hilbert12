/-
Copyright 2026 Anthropic, PBC. Released under the Apache License, Version 2.0.
Adapted from AxiomMath/erh-totally-real, Lib/CM/Colmez/CMSectionNeronFibre.lean,
§2. Modified for this project: restricted imports and rewritten descent and gluing.
-/
import Lib.ClassField.Places.InertiaFieldDVR
import Lib.ClassField.Places.InertiaFieldHensel
import Lib.ClassField.Places.InertiaFieldResidue
import Lib.Shimura.WeakNeron.HomExtension.OrderAction
import Mathlib.AlgebraicGeometry.Sites.Fpqc

/-! Extension over a localization of the ring of integers. Pass to the strictly
Henselian inertia DVR, then descend the extended map along a flat cover.
The two maps on the overlap coincide on a schematically dense pullback of
their generic fibres; no tensor product of fields is assumed to be a field. -/

noncomputable section
namespace TorsionFields.Geometry.CMModel
open AlgebraicGeometry CategoryTheory Limits CommRingCat NumberField New New.ModelDescent
set_option maxHeartbeats 1500000

namespace Neron

/-- The cocycle can be tested after pulling back the dense generic fibre along
both projections of the kernel pair. The two maps to the original generic
fibre then agree since its inclusion is a monomorphism. -/
private theorem cocycle {S A B X U T : Scheme.{0}} (s : B ⟶ S) [IsSeparated s]
    (π : U ⟶ A) [Flat π] (d : T ⟶ U) [Flat d] [QuasiCompact d]
    [IsSchemeTheoreticallyDominant d] (p : X ⟶ A) [Mono p] (t : T ⟶ X)
    (e : d ≫ π = t ≫ p) (h : U ⟶ B) (a : A ⟶ S) (hs : h ≫ s = π ≫ a)
    (f : X ⟶ B) (hf : d ≫ h = t ≫ f) :
    pullback.fst π π ≫ h = pullback.snd π π ≫ h := by
  let x := pullback.fst π π
  let y := pullback.snd π π
  let c := pullback.fst x d
  let b := pullback.fst (c ≫ y) d
  let u := b ≫ pullback.snd x d
  let v := pullback.snd (c ≫ y) d
  have hu : u ≫ d = (b ≫ c) ≫ x := by
    rw [Category.assoc, ← pullback.condition, Category.assoc]
  have hv : v ≫ d = (b ≫ c) ≫ y := pullback.condition.symm.trans (Category.assoc _ _ _).symm
  have he : u ≫ t = v ≫ t := by
    rw [← cancel_mono p, Category.assoc u t, Category.assoc v t, ← e, ← Category.assoc u d,
      ← Category.assoc v d, hu, hv, Category.assoc _ x, Category.assoc _ y, pullback.condition]
  refine hom_ext_of_dominant s ?_ (b ≫ c) ?_
  · rw [Category.assoc, Category.assoc, hs, ← Category.assoc, ← Category.assoc,
      pullback.condition]
  · rw [← Category.assoc, ← Category.assoc, ← hu, ← hv, Category.assoc u d, Category.assoc v d,
      hf, ← Category.assoc u t, ← Category.assoc v t, he]

private theorem extend_of_inertia_dvr {R K V F : Type} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] [CommRing V] [IsDomain V]
    [IsLocalRing V] [Field F] [Algebra V F] [Algebra K F] (hSH : WeakNeron.SH V F)
    (ι : R →+* V) (hι : Function.Injective ι) (hsurj : Surjective (specMap ι))
    (hsq : (algebraMap V F).comp ι = (algebraMap K F).comp (algebraMap R K))
    {A B : Over (Spec (of R))} [IsAbelianScheme A] [IsAbelianScheme B]
    {X Y : Over (Spec (of K))} [AddObj X] [AddObj Y]
    {p : (Over.map (specMap (algebraMap R K))).obj X ⟶ A}
    {q : (Over.map (specMap (algebraMap R K))).obj Y ⟶ B}
    (hp : AdditiveModelChange _ p) (hq : AdditiveModelChange _ q) (f : X ⟶ Y) [IsAdditive f] :
    ∃ g : A ⟶ B, p ≫ g = (Over.map (specMap (algebraMap R K))).map f ≫ q := by
  let _ : Algebra R V := ι.toAlgebra
  have : Module.IsTorsionFree R V := Module.isTorsionFree_iff_algebraMap_injective.mpr hι
  have : Flat (specMap ι) := by
    rw [Flat.SpecMap_iff]
    exact RingHom.flat_algebraMap_iff.2 (inferInstanceAs (Module.Flat R V))
  have := hSH.1
  have := hSH.2.2.2
  let q_V : Spec (of V) ⟶ Spec (of R) := specMap ι
  let A_V := (Over.pullback q_V).obj A
  let B_V := (Over.pullback q_V).obj B
  let X_F := (Over.pullback (specMap (algebraMap K F))).obj X
  let Y_F := (Over.pullback (specMap (algebraMap K F))).obj Y
  let f_F : X_F ⟶ Y_F := (Over.pullback (specMap (algebraMap K F))).map f
  have : IsAdditive f_F := by
    have hcX := Variety.isGroupBaseChange_counit (O := ℤ) (A := X) (specMap (algebraMap K F))
    have hcY := Variety.isGroupBaseChange_counit (O := ℤ) (A := Y) (specMap (algebraMap K F))
    have hcomp {Z : Over (Spec (of F))} (u : Z ⟶ X_F) :
        hcY.pointEquiv (u ≫ f_F) = hcX.pointEquiv u ≫ f := by
      ext1
      simp [IsGroupBaseChange.pointEquiv, f_F, Over.pullback]
    apply isAdditive_of_universal
    apply hcY.pointEquiv.injective
    change hcY.pointEquiv ((_ + _) ≫ f_F) = hcY.pointEquiv ((_ ≫ f_F) + (_ ≫ f_F))
    rw [hcomp, hcX.pointEquiv.map_add, hcY.pointEquiv.map_add, hcomp, hcomp, add_comp]
  have hsq_sp : specMap (algebraMap K F) ≫ specMap (algebraMap R K) =
      specMap (algebraMap V F) ≫ q_V :=
    (spMap_comp_eq rfl).trans (spMap_comp_eq hsq).symm
  obtain ⟨_, hXF, hXF_fst⟩ := compose_linear_base_changes hsq_sp
    (Variety.isGroupBaseChange_counit (O := ℤ) (A := X) (specMap (algebraMap K F))) hp
  obtain ⟨_, hYF, hYF_fst⟩ := compose_linear_base_changes hsq_sp
    (Variety.isGroupBaseChange_counit (O := ℤ) (A := Y) (specMap (algebraMap K F))) hq
  obtain ⟨p_V, hp_V, hp_V_fst⟩ := factor_linear_base_change (specMap (algebraMap V F)) q_V rfl hXF
  obtain ⟨q_V_m, hq_V_m, hq_V_fst⟩ := factor_linear_base_change (specMap (algebraMap V F)) q_V rfl hYF
  obtain ⟨g_V, ⟨_, hg_V⟩, -⟩ := New.WeakNeron.existsUnique_abelian_hom hSH
    (AdditiveModelChange.of_linear hp_V) (AdditiveModelChange.of_linear hq_V_m) f_F
  let π := pullback.fst A.hom q_V
  let ρ := pullback.fst B.hom q_V
  let t := pullback.fst X.hom (specMap (algebraMap K F))
  let h := g_V.left ≫ ρ
  have hpV : p_V.left ≫ π = t ≫ p.left := hp_V_fst.trans hXF_fst
  have hqV : q_V_m.left ≫ ρ = pullback.fst Y.hom (specMap (algebraMap K F)) ≫ q.left :=
    hq_V_fst.trans hYF_fst
  have hh : h ≫ B.hom = π ≫ A.hom := by
    have hw : g_V.left ≫ pullback.snd B.hom q_V = pullback.snd A.hom q_V := g_V.w
    rw [Category.assoc, pullback.condition, ← Category.assoc, hw, pullback.condition]
  have hin : p_V.left ≫ h = t ≫ f.left ≫ q.left := by
    have eg : p_V.left ≫ g_V.left = f_F.left ≫ q_V_m.left := congrArg CommaMorphism.left hg_V
    rw [← Category.assoc, eg, Category.assoc, hqV]
    simp only [f_F, Over.pullback_map_left, pullback.lift_fst_assoc, t, Category.assoc]
  have : Mono (specMap (algebraMap R K)) := by
    have := IsLocalization.epi (nonZeroDivisors R) K
    exact Scheme.Spec.map_mono (ofHom (algebraMap R K)).op
  have : Mono p.left := hp.isPullback.mono_fst_of_mono
  have : IsSchemeTheoreticallyDominant (specMap (algebraMap V F)) :=
    isSchemeTheoreticallyDominant_specMap _ (IsFractionRing.injective V F)
  have : IsSchemeTheoreticallyDominant p_V.left := .of_isPullback hp_V.isPullback.flip
  have : QuasiCompact p_V.left :=
    MorphismProperty.of_isPullback (P := @QuasiCompact) hp_V.isPullback.flip inferInstance
  have : IsOpenImmersion p_V.left := CubePerf.DvrExt.isOpenImmersion_generic hp_V.isPullback
  obtain ⟨g, hg⟩ := IsRegularEpi.exists_of_isKernelPair π (.of_hasPullback π) h
    (cocycle B.hom π p_V.left p.left t hpV h A.hom hh _ hin)
  have hw : g ≫ B.hom = A.hom := by rw [← cancel_epi π, ← Category.assoc, hg, hh]
  refine ⟨Over.homMk g hw, Over.OverMorphism.ext ?_⟩
  change p.left ≫ g = f.left ≫ q.left
  have : IsSchemeTheoreticallyDominant (specMap (algebraMap K F)) :=
    isSchemeTheoreticallyDominant_specMap _ (algebraMap K F).injective
  have : Flat X.hom := MorphismProperty.of_isPullback (P := @Flat) hp.isPullback inferInstance
  refine hom_ext_of_dominant B.hom ?_ t ?_
  · rw [Category.assoc, hw, hp.isPullback.w, Category.assoc, hq.isPullback.w,
      ← Category.assoc, Over.w]
  · rw [← Category.assoc, ← hpV, Category.assoc, hg, hin]

/-- **Local Néron extension over the localization `U_p ⊆ L` at any prime `𝔭` of `Spec (of (𝓞 L))`:**
for any two abelian schemes `A_p, B_p / Spec (of U_p)` and any additive generic-fibre morphism
`f : X ⟶ Y` over `Spec (of L)`, there exists `g_p : A_p ⟶ B_p` extending `f`. -/
theorem exists_abelian_hom_at_prime_dvr {L : Type} [Field L] [NumberField L]
    (𝔭 : PrimeSpectrum (𝓞 L))
    {A_p B_p : Over (Spec (of (Localization.subalgebra L 𝔭.asIdeal.primeCompl
      (fun _ hx ↦ mem_nonZeroDivisors_of_ne_zero fun h0 ↦ hx (h0 ▸ 𝔭.asIdeal.zero_mem)))))}
    [IsAbelianScheme A_p] [IsAbelianScheme B_p]
    {X Y : Over (Spec (of L))} [AddObj X] [AddObj Y]
    {p_p : (Over.map (specMap (Localization.subalgebra L 𝔭.asIdeal.primeCompl
      (fun _ hx ↦ mem_nonZeroDivisors_of_ne_zero fun h0 ↦ hx (h0 ▸ 𝔭.asIdeal.zero_mem))).val.toRingHom)).obj X ⟶ A_p}
    {q_p : (Over.map (specMap (Localization.subalgebra L 𝔭.asIdeal.primeCompl
      (fun _ hx ↦ mem_nonZeroDivisors_of_ne_zero fun h0 ↦ hx (h0 ▸ 𝔭.asIdeal.zero_mem))).val.toRingHom)).obj Y ⟶ B_p}
    (hp_p : IsGroupBaseChange (R := ℤ) _ p_p)
    (hq_p : IsGroupBaseChange (R := ℤ) _ q_p)
    (f : X ⟶ Y) [IsAdditive f] :
    ∃ g_p : A_p ⟶ B_p,
      p_p ≫ g_p = (Over.map (specMap (Localization.subalgebra L 𝔭.asIdeal.primeCompl
        (fun _ hx ↦ mem_nonZeroDivisors_of_ne_zero fun h0 ↦ hx (h0 ▸ 𝔭.asIdeal.zero_mem))).val.toRingHom)).map f ≫ q_p := by
  let hle : 𝔭.asIdeal.primeCompl ≤ nonZeroDivisors (𝓞 L) := fun _ hx ↦
    mem_nonZeroDivisors_of_ne_zero fun h0 ↦ hx (h0 ▸ 𝔭.asIdeal.zero_mem)
  let U_p := Localization.subalgebra L 𝔭.asIdeal.primeCompl hle
  by_cases hbot : 𝔭.asIdeal = ⊥
  · -- At `⊥`, `U_p = L`, so `specMap U_p.val.toRingHom` is an isomorphism!
    have hval_bij : Function.Bijective U_p.val.toRingHom := by
      refine ⟨Subtype.val_injective, fun z ↦ ?_⟩
      obtain ⟨⟨a, d⟩, hz⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 L)) z
      have hd_mem : (d : 𝓞 L) ∈ 𝔭.asIdeal.primeCompl := by
        change (d : 𝓞 L) ∉ 𝔭.asIdeal
        rw [hbot, Ideal.mem_bot]
        exact nonZeroDivisors.ne_zero d.2
      refine ⟨⟨z, ⟨a, d, hd_mem, ?_⟩⟩, rfl⟩
      symm
      rw [IsLocalization.mk'_eq_iff_eq_mul]
      exact hz.symm
    let eR : U_p ≃+* L := RingEquiv.ofBijective U_p.val.toRingHom hval_bij
    have he_iso : IsIso (specMap U_p.val.toRingHom) :=
      ⟨⟨specMap eR.symm.toRingHom,
        (spMap_comp_eq (RingHom.ext fun x ↦ eR.apply_symm_apply x)).trans (Spec.map_id _),
        (spMap_comp_eq (RingHom.ext fun x ↦ eR.symm_apply_apply x)).trans (Spec.map_id _)⟩⟩
    have hp_iso : IsIso p_p.left :=
      MorphismProperty.of_isPullback (P := MorphismProperty.isomorphisms Scheme) hp_p.isPullback.flip he_iso
    have hp_p_w : p_p.left ≫ A_p.hom = X.hom ≫ specMap U_p.val.toRingHom := p_p.w
    have hq_p_w : q_p.left ≫ B_p.hom = Y.hom ≫ specMap U_p.val.toRingHom := q_p.w
    let g_p : A_p ⟶ B_p := Over.homMk (inv p_p.left ≫ f.left ≫ q_p.left) (by
      rw [← cancel_epi p_p.left, Category.assoc, ← Category.assoc p_p.left, IsIso.hom_inv_id,
        Category.id_comp, Category.assoc, hq_p_w, ← Category.assoc, Over.w, hp_p_w])
    refine ⟨g_p, Over.OverMorphism.ext ?_⟩
    change p_p.left ≫ inv p_p.left ≫ f.left ≫ q_p.left = f.left ≫ q_p.left
    rw [← Category.assoc, IsIso.hom_inv_id, Category.id_comp]
  · -- At a nonzero prime `𝔭`, use the strictly Henselian inertia field `(F, V)` of `placeOver v`.
    have : IsDiscreteValuationRing U_p :=
      IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 L) hbot U_p
    have : IsFractionRing U_p L :=
      { map_units := fun y ↦ isUnit_iff_ne_zero.mpr fun h0 ↦
          nonZeroDivisors.ne_zero y.2 (Subtype.ext h0)
        surj := fun z ↦ by
          obtain ⟨⟨a, d⟩, hz⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 L)) z
          refine ⟨⟨algebraMap (𝓞 L) U_p a, ⟨algebraMap (𝓞 L) U_p d,
            mem_nonZeroDivisors_of_ne_zero fun h0 ↦ nonZeroDivisors.ne_zero d.2
              (IsFractionRing.injective (𝓞 L) L ((congrArg Subtype.val h0).trans (map_zero _).symm))⟩⟩, hz⟩
        exists_of_eq := fun {x y} hxy ↦ ⟨1, by simpa using Subtype.ext hxy⟩ }
    let v : FinPlace L := ⟨𝔭.asIdeal, 𝔭.isPrime, hbot⟩
    let φ_Ω : L →+* New.Ω := (IsAlgClosed.lift (M := New.Ω) (R := ℚ) (S := L)).toRingHom
    let _ : Algebra L New.Ω := φ_Ω.toAlgebra
    have : IsScalarTower ℚ L New.Ω := IsScalarTower.of_algebraMap_eq fun q ↦ by
      change algebraMap ℚ New.Ω q = (IsAlgClosed.lift (M := New.Ω) (R := ℚ) (S := L)) (algebraMap ℚ L q)
      rw [AlgHom.commutes]
    have : IsAlgClosure L New.Ω :=
      { isAlgClosed := inferInstance
        isAlgebraic := ⟨fun x ↦ (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).tower_top L⟩ }
    have : IsGalois L New.Ω := {}
    let A_v : ClosurePlace := placeOver v
    have hv : IsPlaceOver A_v v := FinPlace.isPlaceOver_placeOver v
    let F := IntermediateField.fixedField (inertiaGroup Gal(New.Ω/L) A_v)
    let V := A_v.comap F.val.toRingHom
    have hSH : WeakNeron.SH V F :=
      ⟨hv.isDiscreteValuationRing_inertiaField, henselianLocalRing_inertiaField (K := L) A_v,
        hv.isAlgClosed_residue_inertiaField, inferInstance⟩
    -- Build the local injective homomorphism `ι : U_p →+* V` lying over `algebraMap L F`.
    have hmem_V (x : U_p) : algebraMap L F (x : L) ∈ V := by
      obtain ⟨⟨a, d⟩, hx⟩ := IsLocalization.surj 𝔭.asIdeal.primeCompl x
      have hxL : (x : L) * algebraMap (𝓞 L) L d = algebraMap (𝓞 L) L a := congrArg Subtype.val hx
      have ha_le : A_v.valuation (algebraMap L New.Ω (algebraMap (𝓞 L) L a)) ≤ 1 :=
        A_v.valuation_le_one ⟨_, New.Cohomology.algebraMap_ringOfIntegers_mem (K := L) (Ω := New.Ω) A_v a⟩
      have hd_eq : A_v.valuation (algebraMap L New.Ω (algebraMap (𝓞 L) L d)) = 1 := by
        have hd_le : A_v.valuation (algebraMap L New.Ω (algebraMap (𝓞 L) L d)) ≤ 1 :=
          A_v.valuation_le_one ⟨_, New.Cohomology.algebraMap_ringOfIntegers_mem (K := L) (Ω := New.Ω) A_v d⟩
        exact le_antisymm hd_le (not_lt.mp fun hlt ↦ d.2 ((hv d).1 hlt))
      rw [ValuationSubring.mem_comap, ← A_v.valuation_le_one_iff]
      have hval_mul : A_v.valuation (F.val (algebraMap L F (x : L))) *
          A_v.valuation (algebraMap L New.Ω (algebraMap (𝓞 L) L d)) =
          A_v.valuation (algebraMap L New.Ω (algebraMap (𝓞 L) L a)) := by
        rw [← map_mul, show F.val (algebraMap L F (x : L)) = algebraMap L New.Ω (x : L) from rfl,
          ← map_mul, hxL]
      rw [hd_eq, mul_one] at hval_mul
      exact hval_mul ▸ ha_le
    let ι : U_p →+* V := ((algebraMap L F).comp U_p.val.toRingHom).codRestrict V.toSubring hmem_V
    have hι_inj : Function.Injective ι := fun u v huv ↦
      Subtype.ext ((algebraMap L F).injective (congrArg Subtype.val huv))
    have hsq : (algebraMap V F).comp ι = (algebraMap L F).comp (algebraMap U_p L) := rfl
    have hloc_ι : IsLocalHom ι := by
      constructor
      intro x hx_unit
      by_contra hx_nonunit
      have hx_max : x ∈ IsLocalRing.maximalIdeal U_p :=
        (IsLocalRing.mem_maximalIdeal x).2 hx_nonunit
      obtain ⟨⟨a, d⟩, hx⟩ := IsLocalization.surj 𝔭.asIdeal.primeCompl x
      have ha_mem : a ∈ 𝔭.asIdeal := by
        have h1 : algebraMap (𝓞 L) U_p a ∈ IsLocalRing.maximalIdeal U_p := by
          rw [← hx]; exact Ideal.mul_mem_right _ _ hx_max
        exact (IsLocalization.AtPrime.to_map_mem_maximal_iff U_p 𝔭.asIdeal a).1 h1
      have ha_lt : A_v.valuation (algebraMap L New.Ω (algebraMap (𝓞 L) L a)) < 1 :=
        (hv a).2 ha_mem
      have hd_eq : A_v.valuation (algebraMap L New.Ω (algebraMap (𝓞 L) L d)) = 1 :=
        le_antisymm
          (A_v.valuation_le_one ⟨_, New.Cohomology.algebraMap_ringOfIntegers_mem (K := L) (Ω := New.Ω) A_v d⟩)
          (not_lt.mp fun hlt ↦ d.2 ((hv d).1 hlt))
      have hxL : (x : L) * algebraMap (𝓞 L) L d = algebraMap (𝓞 L) L a := congrArg Subtype.val hx
      have hval_lt : A_v.valuation (F.val (ι x : F)) < 1 := by
        have hmul : A_v.valuation (F.val (ι x : F)) *
            A_v.valuation (algebraMap L New.Ω (algebraMap (𝓞 L) L d)) =
            A_v.valuation (algebraMap L New.Ω (algebraMap (𝓞 L) L a)) := by
          rw [← map_mul, show F.val (ι x : F) = algebraMap L New.Ω (x : L) from rfl,
            ← map_mul, hxL]
        rw [hd_eq, mul_one] at hmul
        exact hmul ▸ ha_lt
      let res : V →+* A_v := F.val.toRingHom.restrict V A_v (fun _ hy ↦ hy)
      exact hval_lt.ne ((A_v.valuation_eq_one_iff _).1 (hx_unit.map res))
    have hsurj_ι : Surjective (specMap ι) := ⟨fun Q ↦ by
      by_cases hQ : Q.asIdeal = ⊥
      · refine ⟨⟨⊥, Ideal.isPrime_bot⟩, PrimeSpectrum.ext ?_⟩
        change Ideal.comap ι ⊥ = Q.asIdeal
        rw [hQ, Ideal.comap_bot_of_injective ι hι_inj]
      · have hQ_eq : Q.asIdeal = IsLocalRing.maximalIdeal U_p :=
          IsLocalRing.eq_maximalIdeal (Q.isPrime.isMaximal hQ)
        refine ⟨IsLocalRing.closedPoint V, PrimeSpectrum.ext ?_⟩
        change Ideal.comap ι (IsLocalRing.maximalIdeal V) = Q.asIdeal
        rw [hQ_eq]
        ext y
        simp only [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        exact ⟨fun h hu ↦ h (hu.map ι), fun h hu ↦ h (hloc_ι.map_nonunit y hu)⟩⟩
    exact extend_of_inertia_dvr hSH ι hι_inj hsurj_ι hsq hp_p hq_p f

end Neron
end TorsionFields.Geometry.CMModel
