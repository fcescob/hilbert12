/-
Copyright 2026 Anthropic, PBC. Released under the Apache License, Version 2.0.
Adapted from AxiomMath/erh-totally-real, Lib/CM/Colmez/CMSectionNeronFibre.lean,
§2. Modified for this project: restricted imports and rewritten descent and gluing.
-/
import Research.Geometry.CMNeronLocal

/-! Unique extension of order-linear homomorphisms between given abelian schemes
over a number ring. Spread each local extension to an open neighbourhood by
clearing finitely many denominators. Separatedness and schematic density give
compatibility on overlaps, uniqueness and the group and order identities. -/

noncomputable section
namespace TorsionFields.Geometry.CMModel
open AlgebraicGeometry CategoryTheory Limits CommRingCat NumberField New New.ModelDescent
set_option maxHeartbeats 1500000

/-- The generic point of the ring of integers, with fraction field `L`. -/
abbrev genericBase (L : Type) [Field L] [NumberField L] := specMap (algebraMap (𝓞 L) L)

namespace Neron

/-- Glue local extensions agreeing on a fixed schematically dense fibre. -/
private theorem glue {S X Y T : Scheme.{0}} (a : X ⟶ S) (b : Y ⟶ S) [IsSeparated b]
    (p : T ⟶ X) [QuasiCompact p] [IsSchemeTheoreticallyDominant p] (f : T ⟶ Y)
    (𝒰 : X.OpenCover) (i₀ : 𝒰.I₀) (g : ∀ i, 𝒰.X i ⟶ Y) (η : ∀ i, T ⟶ 𝒰.X i)
    (hg : ∀ i, g i ≫ b = 𝒰.f i ≫ a) (hη : ∀ i, η i ≫ 𝒰.f i = p)
    (he : ∀ i, η i ≫ g i = f) : ∃ h : X ⟶ Y, h ≫ b = a ∧ p ≫ h = f := by
  have compat (i j : 𝒰.I₀) :
      pullback.fst (𝒰.f i) (𝒰.f j) ≫ g i = pullback.snd (𝒰.f i) (𝒰.f j) ≫ g j := by
    let x := pullback.fst (𝒰.f i) (𝒰.f j)
    let y := pullback.snd (𝒰.f i) (𝒰.f j)
    let m := x ≫ 𝒰.f i
    let u := pullback.fst m p
    let v := pullback.snd m p
    have hx : u ≫ x = v ≫ η i := by
      rw [← cancel_mono (𝒰.f i), Category.assoc, Category.assoc, hη]
      exact pullback.condition
    have hy : u ≫ y = v ≫ η j := by
      rw [← cancel_mono (𝒰.f j), Category.assoc, Category.assoc, hη, ← pullback.condition]
      exact pullback.condition
    refine hom_ext_of_dominant b ?_ u ?_
    · rw [Category.assoc, Category.assoc, hg, hg, ← Category.assoc, ← Category.assoc,
        pullback.condition]
    · rw [← Category.assoc, ← Category.assoc, hx, hy, Category.assoc, Category.assoc, he, he]
  refine ⟨𝒰.glueMorphisms g compat, 𝒰.hom_ext _ _ fun i ↦ ?_, ?_⟩
  · rw [← Category.assoc, 𝒰.ι_glueMorphisms, hg]
  · rw [← hη i₀, Category.assoc, 𝒰.ι_glueMorphisms, he]

private lemma exists_abelian_hom_at_prime {L : Type} [Field L] [NumberField L]
    {A B : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] [IsAbelianScheme B]
    {X Y : Over (Spec (of L))} [AddObj X] [AddObj Y]
    {p : (Over.map (genericBase L)).obj X ⟶ A}
    {q : (Over.map (genericBase L)).obj Y ⟶ B}
    (hp : IsGroupBaseChange (R := ℤ) (genericBase L) p)
    (hq : IsGroupBaseChange (R := ℤ) (genericBase L) q)
    (f : X ⟶ Y) [IsAdditive f] (𝔭 : PrimeSpectrum (𝓞 L)) :
    let hle : 𝔭.asIdeal.primeCompl ≤ nonZeroDivisors (𝓞 L) := fun _ hx ↦
      mem_nonZeroDivisors_of_ne_zero fun h0 ↦ hx (h0 ▸ 𝔭.asIdeal.zero_mem)
    let U_p := Localization.subalgebra L 𝔭.asIdeal.primeCompl hle
    let b_p : Spec (of U_p) ⟶ Spec (of (𝓞 L)) := specMap (algebraMap (𝓞 L) U_p)
    ∃ g_p : (Over.pullback b_p).obj A ⟶ (Over.pullback b_p).obj B,
      ∃ (p_p : (Over.map (specMap U_p.val.toRingHom)).obj X ⟶ (Over.pullback b_p).obj A)
        (q_p : (Over.map (specMap U_p.val.toRingHom)).obj Y ⟶ (Over.pullback b_p).obj B),
        p_p.left ≫ pullback.fst A.hom b_p = p.left ∧
        q_p.left ≫ pullback.fst B.hom b_p = q.left ∧
        p_p ≫ g_p = (Over.map (specMap U_p.val.toRingHom)).map f ≫ q_p := by
  intro hle U_p b_p
  obtain ⟨p_p, hp_p, hp_p_fst⟩ :=
    factor_linear_base_change (specMap U_p.val.toRingHom) b_p
      (spMap_comp_eq U_p.val.comp_algebraMap) hp
  obtain ⟨q_p, hq_p, hq_p_fst⟩ :=
    factor_linear_base_change (specMap U_p.val.toRingHom) b_p
      (spMap_comp_eq U_p.val.comp_algebraMap) hq
  obtain ⟨g_p, hg_p⟩ := exists_abelian_hom_at_prime_dvr 𝔭
    (AdditiveModelChange.of_linear hp_p) (AdditiveModelChange.of_linear hq_p) f
  exact ⟨g_p, p_p, q_p, hp_p_fst, hq_p_fst, hg_p⟩

/-- A map over the localization at a prime spreads to a principal open containing it. -/
private lemma spread_at_prime {L : Type} [Field L] [NumberField L]
    {A B : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] [IsAbelianScheme B]
    {X Y : Over (Spec (of L))} [AddObj X] [AddObj Y]
    {p : (Over.map (genericBase L)).obj X ⟶ A}
    {q : (Over.map (genericBase L)).obj Y ⟶ B}
    (hp : AdditiveModelChange _ p) (hq : AdditiveModelChange _ q)
    (f : X ⟶ Y) [IsAdditive f] (𝔭 : PrimeSpectrum (𝓞 L)) :
    ∃ (T : Scheme.{0}) (b : T ⟶ Spec (of (𝓞 L))), IsOpenImmersion b ∧ 𝔭 ∈ Set.range b ∧
      ∃ (g : pullback A.hom b ⟶ B.left) (η : X.left ⟶ pullback A.hom b),
        g ≫ B.hom = pullback.fst _ _ ≫ A.hom ∧ η ≫ pullback.fst _ _ = p.left ∧
        η ≫ g = f.left ≫ q.left := by
  have hle : 𝔭.asIdeal.primeCompl ≤ nonZeroDivisors (𝓞 L) := fun _ hx ↦
    mem_nonZeroDivisors_of_ne_zero fun h0 ↦ hx (h0 ▸ 𝔭.asIdeal.zero_mem)
  let U_p := Localization.subalgebra L 𝔭.asIdeal.primeCompl hle
  let b_p : Spec (of U_p) ⟶ Spec (of (𝓞 L)) := specMap (algebraMap (𝓞 L) U_p)
  obtain ⟨g_p, p_p, q_p, hp_p_fst, hq_p_fst, hg_p⟩ := exists_abelian_hom_at_prime hp hq f 𝔭
  have hgp_w : g_p.left ≫ pullback.snd B.hom b_p = pullback.snd A.hom b_p := g_p.w
  obtain ⟨s, hs⟩ := ModelDescent.comparison_map A B ((Over.pullback b_p).obj A)
    (pullback.fst A.hom b_p) (g_p.left ≫ pullback.fst B.hom b_p)
    (IsPullback.of_hasPullback A.hom b_p) (by
      rw [Category.assoc, pullback.condition, ← Category.assoc, hgp_w]; rfl)
  obtain ⟨r, hr⟩ := IsLocalization.exist_integer_multiples 𝔭.asIdeal.primeCompl s id
  let U_r := Localization.subalgebra L (Submonoid.powers r.val) (Submonoid.powers_le.mpr (hle r.2))
  have hU_le : U_r ≤ U_p := by
    rintro y ⟨num, pow, ⟨n, rfl⟩, rfl⟩
    exact ⟨num, r.val ^ n, Submonoid.pow_mem _ r.2 n, rfl⟩
  let incl : U_r →+* U_p := (Subalgebra.inclusion hU_le).toRingHom
  have hs_mem : ∀ x ∈ s, x ∈ incl.range := by
    intro x hx
    obtain ⟨a, ha⟩ := hr x hx
    have hx_mem : (x : L) ∈ U_r := by
      refine ⟨a, r.val, Submonoid.mem_powers _, ?_⟩
      symm
      rw [IsLocalization.mk'_eq_iff_eq_mul, mul_comm]
      rw [Algebra.smul_def] at ha
      exact congrArg Subtype.val ha
    exact ⟨⟨(x : L), hx_mem⟩, Subtype.ext rfl⟩
  let b_r : Spec (of U_r) ⟶ Spec (of (𝓞 L)) := specMap (algebraMap (𝓞 L) U_r)
  have hb_comp : specMap incl ≫ b_r = b_p := spMap_comp_eq rfl
  let u_A : ((Over.pullback b_p).obj A).left ⟶ ((Over.pullback b_r).obj A).left :=
    pullback.lift (pullback.fst A.hom b_p) (pullback.snd A.hom b_p ≫ specMap incl)
      (by rw [Category.assoc, hb_comp, pullback.condition])
  let v_B : ((Over.pullback b_p).obj A).left ⟶ ((Over.pullback b_r).obj B).left :=
    pullback.lift (g_p.left ≫ pullback.fst B.hom b_p) (pullback.snd A.hom b_p ≫ specMap incl)
      (by rw [Category.assoc, pullback.condition, ← Category.assoc, hgp_w, Category.assoc, hb_comp])
  obtain ⟨g_r, hg_r⟩ := hs U_r incl (algebraMap (𝓞 L) U_r) (algebraMap (𝓞 L) U_r)
    (Subalgebra.inclusion_injective hU_le) rfl rfl hs_mem
    ((Over.pullback b_r).obj A) ((Over.pullback b_r).obj B)
    (pullback.fst A.hom b_r) (pullback.fst B.hom b_r) u_A v_B
    (IsPullback.of_hasPullback _ _) (IsPullback.of_hasPullback _ _)
    (pullback.lift_fst _ _ _) (pullback.lift_fst _ _ _)
    (pullback.lift_snd _ _ _) (pullback.lift_snd _ _ _)
  refine ⟨_, b_r, IsOpenImmersion.of_isLocalization r.val, ?_,
    g_r.left ≫ pullback.fst B.hom b_r, p_p.left ≫ u_A, ?_, ?_, ?_⟩
  · change 𝔭 ∈ Set.range (PrimeSpectrum.comap (algebraMap (𝓞 L) U_r))
    rw [PrimeSpectrum.localization_away_comap_range U_r r.val]
    exact r.2
  · have hw : g_r.left ≫ pullback.snd B.hom b_r = pullback.snd A.hom b_r := g_r.w
    rw [Category.assoc, pullback.condition, ← Category.assoc, hw, pullback.condition]
  · rw [Category.assoc, pullback.lift_fst, hp_p_fst]
  · have hgl : p_p.left ≫ g_p.left = f.left ≫ q_p.left := congrArg CommaMorphism.left hg_p
    rw [Category.assoc, ← Category.assoc u_A, hg_r, pullback.lift_fst,
      ← Category.assoc, hgl, Category.assoc, hq_p_fst]

end Neron

/-- **Global Néron mapping property for abelian schemes over `Spec (of (𝓞 L))`:**
for ANY number field `L`, ANY two abelian schemes `A, B : Over (Spec (of (𝓞 L)))`, and ANY
additive morphism `f : X ⟶ Y` between their generic fibres over `Spec (of L)`, there exists a
**UNIQUE** global additive morphism `g : A ⟶ B` over ALL of `Spec (of (𝓞 L))` extending `f`. -/
theorem existsUnique_abelian_hom_numberField {L : Type} [Field L] [NumberField L]
    {A B : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] [IsAbelianScheme B]
    {X Y : Over (Spec (of L))} [AddObj X] [AddObj Y]
    {p : (Over.map (genericBase L)).obj X ⟶ A}
    {q : (Over.map (genericBase L)).obj Y ⟶ B}
    (hp : IsGroupBaseChange (R := ℤ) (genericBase L) p)
    (hq : IsGroupBaseChange (R := ℤ) (genericBase L) q)
    (f : X ⟶ Y) [IsAdditive f] :
    ∃! g : A ⟶ B, IsAdditive g ∧ p ≫ g = (Over.map (genericBase L)).map f ≫ q := by
  classical
  choose T b hOpen hmem g η hg hη he using Neron.spread_at_prime hp hq f
  let 𝒱 : (Spec (of (𝓞 L))).OpenCover := {
    I₀ := PrimeSpectrum (𝓞 L), X := T, f := b
    mem₀ := by
      rw [Scheme.presieve₀_mem_precoverage_iff]
      exact ⟨fun x ↦ ⟨x, hmem x⟩, hOpen⟩ }
  have : IsSchemeTheoreticallyDominant (genericBase L) :=
    isSchemeTheoreticallyDominant_specMap _ (IsFractionRing.injective (𝓞 L) L)
  have : IsSchemeTheoreticallyDominant p.left := .of_isPullback hp.isPullback.flip
  have : QuasiCompact p.left :=
    MorphismProperty.of_isPullback (P := @QuasiCompact) hp.isPullback.flip inferInstance
  obtain ⟨u, hu, eu⟩ := Neron.glue A.hom B.hom p.left (f.left ≫ q.left) (𝒱.pullback₁ A.hom)
    (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (𝓞 L)) g η hg hη he
  let g : A ⟶ B := Over.homMk u hu
  have hg_gen : p ≫ g = (Over.map (genericBase L)).map f ≫ q := Over.OverMorphism.ext eu
  have : IsLinear (R := ℤ) f := ⟨fun n ↦ by simp [AddGrpObj.zsmul_comp]⟩
  have hg_lin : IsLinear (R := ℤ) g := ModelDescent.isLinear_of_fibre_map hp hq f g hg_gen
  refine ⟨g, ⟨hg_lin.toIsAddMonHom, hg_gen⟩, fun g' ⟨_, hg'_gen⟩ ↦ ?_⟩
  exact Over.OverMorphism.ext (hom_ext_of_dominant B.hom (g'.w.trans g.w.symm) p.left
    ((congrArg CommaMorphism.left hg'_gen).trans (congrArg CommaMorphism.left hg_gen).symm))

/-- **Global Néron mapping property for `D`-linear homomorphisms over `Spec (of (𝓞 L))`:**
for any shared ring `D` (e.g. `D = 𝓞 k`) acting on `A` and `B`, a `D`-linear generic-fibre
morphism `f : X ⟶ Y` extends uniquely to a global `D`-linear morphism `g : A ⟶ B`. -/
theorem existsUnique_abelian_linearHom_numberField {L D : Type} [Field L] [NumberField L] [Ring D]
    {A B : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] [IsAbelianScheme B]
    [ModuleObj D A] [ModuleObj D B]
    {X Y : Over (Spec (of L))} [AddObj X] [AddObj Y] [ModuleObj D X] [ModuleObj D Y]
    {p : (Over.map (genericBase L)).obj X ⟶ A}
    {q : (Over.map (genericBase L)).obj Y ⟶ B}
    (hp : IsGroupBaseChange (R := D) (genericBase L) p)
    (hq : IsGroupBaseChange (R := D) (genericBase L) q)
    (f : X ⟶ Y) [IsLinear (R := D) f] :
    ∃! g : A ⟶ B, IsLinear (R := D) g ∧ p ≫ g = (Over.map (genericBase L)).map f ≫ q := by
  obtain ⟨g, ⟨_, hg_gen⟩, huniq⟩ := existsUnique_abelian_hom_numberField
    (AdditiveModelChange.of_linear hp) (AdditiveModelChange.of_linear hq) f
  have : IsSchemeTheoreticallyDominant (genericBase L) :=
    isSchemeTheoreticallyDominant_specMap _ (IsFractionRing.injective (𝓞 L) L)
  have hg_lin : IsLinear (R := D) g := ModelDescent.isLinear_of_fibre_map hp hq f g hg_gen
  refine ⟨g, ⟨hg_lin, hg_gen⟩, fun g' ⟨hg'_lin, hg'_gen⟩ ↦
    huniq g' ⟨hg'_lin.toIsAddMonHom, hg'_gen⟩⟩

section Pullback

variable {L D : Type} [Field L] [NumberField L] [Ring D]
  {A B : Over (Spec (of (𝓞 L)))}

private theorem pullback_map_eq_iff {S T : Scheme.{0}} (j : T ⟶ S) {U V : Over S}
    (g : U ⟶ V) (f : (Over.pullback j).obj U ⟶ (Over.pullback j).obj V) :
    (Over.pullback j).map g = f ↔ (Over.mapPullbackAdj j).counit.app U ≫ g =
      (Over.map j).map f ≫ (Over.mapPullbackAdj j).counit.app V := by
  rw [← ((Over.mapPullbackAdj j).homEquiv _ V).symm.injective.eq_iff,
    Adjunction.homEquiv_counit, Adjunction.homEquiv_counit]
  exact iff_of_eq (congrArg (· = _) ((Over.mapPullbackAdj j).counit.naturality g))

/-- Equality on the generic fibre determines a map out of a flat model into a
separated model, without a linearity assumption. -/
theorem generic_fibre_hom_ext [Flat A.hom] [IsSeparated B.hom] {g h : A ⟶ B}
    (e : (Over.pullback (genericBase L)).map g = (Over.pullback (genericBase L)).map h) :
    g = h := by
  have : IsSchemeTheoreticallyDominant (genericBase L) :=
    isSchemeTheoreticallyDominant_specMap _ (IsFractionRing.injective (𝓞 L) L)
  exact over_ext (genericBase L) g h (((pullback_map_eq_iff _ _ _).mp e).trans
    ((pullback_map_eq_iff _ h _).mp rfl).symm)

variable [IsAbelianScheme A] [IsAbelianScheme B]

/-- The additive restriction map to the canonical generic fibres is bijective. -/
theorem existsUnique_additive_extension
    (f : (Over.pullback (genericBase L)).obj A ⟶ (Over.pullback (genericBase L)).obj B)
    [IsAdditive f] : ∃! g : A ⟶ B, IsAdditive g ∧ (Over.pullback (genericBase L)).map g = f := by
  obtain ⟨g, ⟨hg, e⟩, -⟩ := existsUnique_abelian_hom_numberField
    (AdditiveModelChange.of_linear (Variety.isGroupBaseChange_counit (O := ℤ) (A := A) (genericBase L)))
    (AdditiveModelChange.of_linear (Variety.isGroupBaseChange_counit (O := ℤ) (A := B) (genericBase L))) f
  have eg := (pullback_map_eq_iff _ g f).mpr e
  exact ⟨g, ⟨hg, eg⟩, fun h hh ↦ generic_fibre_hom_ext (hh.2.trans eg.symm)⟩

/-- An order-linear map of the generic fibres extends over the entire number ring,
uniquely even among underlying scheme morphisms. Take `D = 𝓞 E` for the CM order. -/
theorem existsUnique_linear_extension [ModuleObj D A] [ModuleObj D B]
    (f : (Over.pullback (genericBase L)).obj A ⟶ (Over.pullback (genericBase L)).obj B)
    [IsLinear (R := D) f] :
    ∃! g : A ⟶ B, IsLinear (R := D) g ∧ (Over.pullback (genericBase L)).map g = f := by
  obtain ⟨g, ⟨hg, e⟩, -⟩ := existsUnique_abelian_linearHom_numberField
    (Variety.isGroupBaseChange_counit (O := D) (A := A) (genericBase L))
    (Variety.isGroupBaseChange_counit (O := D) (A := B) (genericBase L)) f
  have eg := (pullback_map_eq_iff _ g f).mpr e
  exact ⟨g, ⟨hg, eg⟩, fun h hh ↦ generic_fibre_hom_ext (hh.2.trans eg.symm)⟩

end Pullback

#print axioms existsUnique_abelian_hom_numberField
#print axioms existsUnique_abelian_linearHom_numberField
#print axioms generic_fibre_hom_ext
#print axioms existsUnique_additive_extension
#print axioms existsUnique_linear_extension
end TorsionFields.Geometry.CMModel
