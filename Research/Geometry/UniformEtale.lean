import Research.Geometry.BranchDVR
import Research.Geometry.UniformAffine
import Research.Geometry.UniformChart
import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-! A common étale locus for finite dominant maps with bounded branch set. -/
noncomputable section
namespace TorsionFields.Geometry.VerticalBranch
open AlgebraicGeometry CategoryTheory IsLocalRing CoprimeLifting

variable {X Y : Scheme.{0}}

private lemma map_maximalIdeal_of_arrowIso {R S R' S' : CommRingCat.{0}}
    [IsLocalRing R] [IsLocalRing S] [IsLocalRing R'] [IsLocalRing S']
    {f : R ⟶ S} {g : R' ⟶ S'} (i : Arrow.mk f ≅ Arrow.mk g)
    (h : (maximalIdeal R).map f.hom = maximalIdeal S) :
    (maximalIdeal R').map g.hom = maximalIdeal S' := by
  let a : R ≅ R' := Arrow.leftFunc.mapIso i
  let b : S ≅ S' := Arrow.rightFunc.mapIso i
  have ha : (maximalIdeal R).map a.hom.hom = maximalIdeal R' :=
    map_ringEquiv_maximalIdeal a.commRingCatIsoToRingEquiv
  have hs : a.hom ≫ g = f ≫ b.hom := Arrow.w i.hom
  rw [← ha, Ideal.map_map, ← CommRingCat.hom_comp, hs, CommRingCat.hom_comp, ← Ideal.map_map, h]
  exact map_ringEquiv_maximalIdeal b.commRingCatIsoToRingEquiv

/-- Compare the stalk test with the localizations used in the affine purity criterion.
The comparison works for arbitrary affine neighborhoods, not only finite maps. -/
lemma clearOver_of_clear_fiber (g : X ⟶ Y) {U : Y.Opens} (hU : IsAffineOpen U)
    {V : X.Opens} (hV : IsAffineOpen V) (e : V ≤ g ⁻¹ᵁ U) (q : PrimeSpectrum Γ(Y, U))
    (h : ∀ x : X, g x = hU.fromSpec q → Clear g x) :
    letI := (g.appLE U V e).hom.toAlgebra
    ClearOver Γ(X, V) q.asIdeal := by
  let := (g.appLE U V e).hom.toAlgebra
  intro r hr hrq
  have hs : Function.Surjective hV.primeIdealOf := hV.isoSpec.hom.homeomorph.surjective
  obtain ⟨⟨x, hx⟩, he⟩ := hs ⟨r, hr⟩
  have he' : (hV.primeIdealOf ⟨x, hx⟩).asIdeal = r := congrArg PrimeSpectrum.asIdeal he
  subst r
  have hq : q = hU.primeIdealOf ⟨g x, e hx⟩ := by
    rw [← IsAffineOpen.comap_primeIdealOf_appLE U hU V hV e hx]
    exact PrimeSpectrum.ext hrq.1
  subst q
  exact map_maximalIdeal_of_arrowIso (IsAffineOpen.arrowStalkMapIso g U hU V hV e hx)
    (h x (hU.fromSpec_primeIdealOf ⟨g x, e hx⟩).symm)

lemma heightOne_fromSpec_iff [IsIntegral Y] {U : Y.Opens} (hU : IsAffineOpen U)
    (q : PrimeSpectrum Γ(Y, U)) : HeightOne (hU.fromSpec q) ↔ q.asIdeal.height = 1 := by
  have hs : Function.Surjective hU.primeIdealOf := hU.isoSpec.hom.homeomorph.surjective
  obtain ⟨y, rfl⟩ := hs q
  rw [hU.fromSpec_primeIdealOf, heightOne_iff_height_primeIdealOf hU y]

/-- Étaleness of the localized sections map gives étaleness of the actual
restriction over the corresponding principal open. -/
lemma etale_restrict_basicOpen_of_awayMap (g : X ⟶ Y) {U : Y.Opens} (hU : IsAffineOpen U)
    (hV : IsAffineOpen (g ⁻¹ᵁ U)) (b : Γ(Y, U))
    (h : (Localization.awayMap (g.app U).hom b).Etale) : Etale (g ∣_ Y.basicOpen b) := by
  have : IsAffine (Y.basicOpen b) := hU.basicOpen b
  have : IsAffine (g ⁻¹ᵁ Y.basicOpen b) := by
    rw [Scheme.preimage_basicOpen]
    exact hV.basicOpen _
  have he : (g ⁻¹ᵁ Y.basicOpen b).ι ''ᵁ ((g ∣_ Y.basicOpen b) ⁻¹ᵁ ⊤) =
      X.basicOpen (g.appLE U _ le_rfl b) := by
    rw [image_morphismRestrict_preimage, Scheme.Opens.ι_image_top, Scheme.preimage_basicOpen,
      Scheme.Hom.appLE_eq_app]
  have := hU.isLocalization_basicOpen b
  have := hV.isLocalization_basicOpen (g.appLE U _ le_rfl b)
  rw [HasRingHomProperty.iff_of_isAffine (P := @Etale), Scheme.Hom.appTop, morphismRestrict_app']
  refine (g.appLE_congr (image_morphismRestrict_preimage g (Y.basicOpen b) ⊤).le
    (Scheme.Opens.ι_image_top _) he (fun φ ↦ φ.hom.Etale)).mpr ?_
  rw [IsAffineOpen.appLE_eq_away_map g hU hV, CommRingCat.hom_ofHom,
    ← RingHom.Etale.respectsIso.isLocalization_away_iff, Scheme.Hom.appLE_eq_app]
  exact h

variable {k σ A : Type*} [Field k] [CharZero k] [Finite σ] [CommRing A]
  [Algebra (MvPolynomial σ k) A] [Algebra k A] [IsScalarTower k (MvPolynomial σ k) A]

/-- One dense affine open, chosen before the self-map, works for every finite
dominant self-map whose branch divisors belong to `T`. Only normality of the
source and a finite étale chart on the target are needed for purity. -/
theorem exists_uniform_etale_open {Z : Scheme.{0}} [IsIntegral Z]
    (hn : ∀ x : Z, IsIntegrallyClosed (Z.presheaf.stalk x))
    {U : Z.Opens} (hU : IsAffineOpen U) [Nonempty U]
    [Algebra A Γ(Z, U)] [Module.Finite A Γ(Z, U)] [Algebra.Etale A Γ(Z, U)]
    (s : MvPolynomial σ k) [IsLocalization.Away s A]
    {T : Set Z} (hT : T.Finite) (hh : ∀ x ∈ T, HeightOne x) :
    ∃ W : Z.Opens, W ≤ U ∧ Dense (W : Set Z) ∧ IsAffineOpen W ∧ Disjoint (W : Set Z) T ∧
      ∀ (g : Z ⟶ Z) [IsFinite g] [IsDominant g], branch g ⊆ T → Etale (g ∣_ W) := by
  have hQ : (hU.fromSpec ⁻¹' T).Finite := hT.preimage hU.fromSpec.injective.injOn
  obtain ⟨t, -, hd, hvan, het⟩ := exists_uniform_etale_chart.{0} (A := A) s hQ
    fun q hq ↦ (heightOne_fromSpec_iff hU q).mp (hh _ hq)
  let b := algebraMap A Γ(Z, U) (algebraMap (MvPolynomial σ k) A t)
  refine ⟨Z.basicOpen b, Z.basicOpen_le b, ?_, hU.basicOpen b, ?_, ?_⟩
  · obtain ⟨q, hq⟩ := hd.nonempty
    refine (Z.basicOpen b).isOpen.dense ⟨hU.fromSpec q, ?_⟩
    change q ∈ hU.fromSpec ⁻¹ᵁ Z.basicOpen b
    rw [hU.fromSpec_preimage_basicOpen]
    exact hq
  · refine Set.disjoint_left.mpr fun x hx hxT ↦ ?_
    let q := hU.primeIdealOf ⟨x, Z.basicOpen_le b hx⟩
    have he : hU.fromSpec q = x := hU.fromSpec_primeIdealOf _
    have hq : q ∈ hU.fromSpec ⁻¹ᵁ Z.basicOpen b := by
      change hU.fromSpec q ∈ Z.basicOpen b
      rwa [he]
    rw [hU.fromSpec_preimage_basicOpen] at hq
    exact (PrimeSpectrum.mem_basicOpen b q).mp hq (hvan q (show hU.fromSpec q ∈ T by rwa [he]))
  · intro g _ _ hg
    have hV := hU.preimage g
    obtain ⟨x, hx⟩ := (IsDominant.denseRange (f := g)).exists_mem_open U.isOpen
      (Set.nonempty_coe_sort.mp ‹Nonempty U›)
    have : Nonempty (g ⁻¹ᵁ U) := ⟨⟨x, hx⟩⟩
    have := normal_sections hn hV
    have := IsSchemeTheoreticallyDominant.of_isDominant g
    let := (g.app U).hom.toAlgebra
    have : Module.Finite Γ(Z, U) Γ(Z, g ⁻¹ᵁ U) := g.finite_app U hU
    have : FaithfulSMul Γ(Z, U) Γ(Z, g ⁻¹ᵁ U) :=
      (faithfulSMul_iff_algebraMap_injective _ _).mpr (g.app_injective U)
    apply etale_restrict_basicOpen_of_awayMap g hU hV b
    apply het Γ(Z, g ⁻¹ᵁ U)
    intro q hq hnot
    have hclear := (notMem_branch_iff (f := g) ((heightOne_fromSpec_iff hU q).mpr hq)).mp
      (fun h ↦ hnot (hg h))
    have hc := clearOver_of_clear_fiber g hU hV le_rfl q hclear
    rw [Scheme.Hom.appLE_eq_app] at hc
    exact hc

section FiniteType

variable {K : Type} [Field K] [CharZero K] {Z : Scheme.{0}} [IsIntegral Z]
  (π : Z ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType π]
  (hn : ∀ x : Z, IsIntegrallyClosed (Z.presheaf.stalk x))
  {T : Set Z} (hT : T.Finite) (hh : ∀ x ∈ T, HeightOne x)

include π hn hT hh

/-- In any prescribed nonempty open of the normal integral variety, there is
a dense affine open over which all the covers with branch set in `T` are étale. -/
theorem exists_uniform_etale_open_le (V : Z.Opens) [Nonempty V] :
    ∃ W : Z.Opens, W ≤ V ∧ Dense (W : Set Z) ∧ IsAffineOpen W ∧ Disjoint (W : Set Z) T ∧
      ∀ (g : Z ⟶ Z) [IsFinite g] [IsDominant g], branch g ⊆ T → Etale (g ∣_ W) := by
  obtain ⟨U, hUV, _, hU, d, s, -, _, -, -, _, _⟩ := exists_affine_finite_etale_chart π V
  obtain ⟨W, hWU, hW⟩ := exists_uniform_etale_open (A := Localization.Away s) hn hU s hT hh
  exact ⟨W, hWU.trans hUV, hW⟩

/-- A finite bound on the branch divisors gives a single dense affine étale locus. -/
theorem exists_uniform_etale_open_of_finite_branch :
    ∃ W : Z.Opens, Dense (W : Set Z) ∧ IsAffineOpen W ∧ Disjoint (W : Set Z) T ∧
      ∀ (g : Z ⟶ Z) [IsFinite g] [IsDominant g], branch g ⊆ T → Etale (g ∣_ W) := by
  have : Nonempty (⊤ : Z.Opens) := ⟨⟨genericPoint Z, trivial⟩⟩
  obtain ⟨W, -, hW⟩ := exists_uniform_etale_open_le π hn hT hh ⊤
  exact ⟨W, hW⟩

end FiniteType

#print axioms exists_uniform_etale_open_le
#print axioms exists_uniform_etale_open_of_finite_branch
#print axioms clearOver_of_clear_fiber
#print axioms etale_restrict_basicOpen_of_awayMap
#print axioms exists_uniform_etale_open
end TorsionFields.Geometry.VerticalBranch
