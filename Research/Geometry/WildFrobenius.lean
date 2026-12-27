import Research.Geometry.WildFrobeniusAffine
import Research.Geometry.WildFrobeniusChart
import Research.Geometry.QuotientModel
import Lib.General.Algebra.RegularLocal.RegularSmooth
import Mathlib.RingTheory.TensorProduct.Quotient

/-! Lifted evaluations imply Frobenius on the full special fibre of a finite
group quotient. No restriction on residue characteristic or ramification. -/
noncomputable section
namespace TorsionFields.Geometry.CMModel.Wild
open AlgebraicGeometry CategoryTheory NumberField ReturnComparison IsLocalRing
open TauCeti.InvariantQuotient

variable {A R : Type} [CommRing A] [CommRing R]

/-- Smooth affine charts have reduced fibres at maximal ideals. -/
lemma radical_map_of_smooth {f : R →+* A} (hf : f.Smooth) (w : Ideal R) [w.IsMaximal] :
    (w.map f).IsRadical := by
  let := f.toAlgebra
  have : Algebra.Smooth R A := hf
  let := Ideal.Quotient.field w
  rw [Ideal.isRadical_iff_quotient_reduced]
  change _root_.IsReduced (A ⧸ w.map (algebraMap R A))
  let e := Algebra.TensorProduct.quotIdealMapEquivQuotTensor A w
  have : _root_.IsReduced (TensorProduct R (R ⧸ w) A) := by
    apply isReduced_ofLocalizationMaximal
    intro J hJ
    have := New.RegularLocal.isDomain_localization_of_smooth (R ⧸ w) _ J
    infer_instance
  exact isReduced_of_injective e e.injective

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
variable {X Y : Scheme.{0}} {π : Y ⟶ Base L} {q : Y ⟶ X} {ψ : X ⟶ X} {v : Place K}

/-- Points over `w` lifting to a local test ring torsion free over `𝓞 L`,
with the coordinate congruence downstairs modulo the extension of `v`.
The point and the test ring may both vary; for instance the lifts can be
prime-to-residue-characteristic torsion sections. -/
def liftSet (π : Y ⟶ Base L) (q : Y ⟶ X) (ψ : X ⟶ X) (v : Place K) (w : Place L) : Set Y :=
  {y | (π y).asIdeal = w.asIdeal ∧
    ∃ (D : Type) (_ : CommRing D) (_ : IsLocalRing D) (i : 𝓞 L →+* D)
      (P : Spec (CommRingCat.of D) ⟶ Y), RegularScalars i ∧ P ≫ π = sp i ∧
      P (closedPoint D) = y ∧ Evaluates ψ (norm v)
        ((v.asIdeal.map (algebraMap (𝓞 K) (𝓞 L))).map i) (P ≫ q)}

/-- Density is required separately over each prime above `v`. -/
def DenseLifts (π : Y ⟶ Base L) (q : Y ⟶ X) (ψ : X ⟶ X) (v : Place K) : Prop :=
  ∀ w : Place L, v.asIdeal.map (algebraMap (𝓞 K) (𝓞 L)) ≤ w.asIdeal →
    {y | (π y).asIdeal = w.asIdeal} ⊆ closure (liftSet π q ψ v w)

private lemma factor_local {D : Type} [CommRing D] [IsLocalRing D]
    (u : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion u]
    (P : Spec (CommRingCat.of D) ⟶ Y) {x : PrimeSpectrum A} (hx : P (closedPoint D) = u x) :
    ∃ e : A →+* D, sp e ≫ u = P ∧ PrimeSpectrum.comap e (closedPoint D) = x := by
  have hr : Set.range P ⊆ Set.range u := by
    rintro _ ⟨t, rfl⟩
    exact ((specializes_closedPoint t).map P.continuous).mem_open
      u.isOpenEmbedding.isOpen_range ⟨x, hx.symm⟩
  obtain ⟨e, he⟩ := Spec.map_surjective (IsOpenImmersion.lift u P hr)
  have he' : sp e.hom ≫ u = P := by
    change Spec.map e ≫ u = P
    rw [he, IsOpenImmersion.lift_fac]
  refine ⟨e.hom, he', u.isOpenEmbedding.injective ?_⟩
  change (sp e.hom ≫ u) (closedPoint D) = u x
  rwa [he']

omit [NumberField K] in
/-- Divisibility upstairs on any affine open. Restricting the lift family
to the open preserves density because the open immersion is an open map. -/
theorem DenseLifts.mem_on_affine (h : DenseLifts π q ψ v)
    (u : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion u] (f : 𝓞 L →+* A)
    (hu : u ≫ π = sp f) (hf : RegularScalars f)
    (hr : ∀ w : Place L, v.asIdeal.map (algebraMap (𝓞 K) (𝓞 L)) ≤ w.asIdeal →
      (w.asIdeal.map f).IsRadical) (b : A)
    (hb : ∀ (D : Type) [CommRing D] (e : A →+* D),
      Evaluates ψ (norm v) ((v.asIdeal.map (algebraMap (𝓞 K) (𝓞 L))).map (e.comp f))
        ((sp e ≫ u) ≫ q) →
      e b ∈ (v.asIdeal.map (algebraMap (𝓞 K) (𝓞 L))).map (e.comp f)) :
    b ∈ (v.asIdeal.map (algebraMap (𝓞 K) (𝓞 L))).map f := by
  refine mem_map_of_dense hf (Ideal.map_ne_bot_of_ne_bot v.ne_bot) hr ?_
  intro w hw
  have hbase (x : PrimeSpectrum A) : π (u x) = PrimeSpectrum.comap f x := by
    change (u ≫ π) x = sp f x
    rw [hu]
  have hs : PrimeSpectrum.zeroLocus (w.asIdeal.map f : Set A) ⊆
      u ⁻¹' closure (liftSet π q ψ v w) := by
    intro x hx
    apply h w hw
    change (π (u x)).asIdeal = w.asIdeal
    rw [hbase]
    exact (w.isMaximal.eq_of_le (PrimeSpectrum.comap f x).isPrime.ne_top
      (Ideal.map_le_iff_le_comap.mp hx)).symm
  refine (hs.trans u.isOpenEmbedding.isOpenMap.preimage_closure_subset_closure_preimage).trans
    (closure_mono ?_)
  rintro x ⟨hx, D, _, _, i, P, hi, hP, hxP, hv⟩
  obtain ⟨e, he, he'⟩ := factor_local u P hxP
  have hie : i = e.comp f := by
    apply sp_inj
    rw [sp_comp, ← hu, ← Category.assoc, he, hP]
  subst i
  rw [← he] at hv
  exact ⟨(congrArg PrimeSpectrum.asIdeal (hbase x)).symm.trans hx,
    D, inferInstance, e, closedPoint D, hi, he', hb D e hv⟩

/-- Transfer the ideal test to invariant coordinates. The group may act
semilinearly over `𝓞 L`; only the `𝓞 K`-structure has to descend. -/
theorem DenseLifts.detects [Smooth π] (h : DenseLifts π q ψ v)
    {G : Type*} [Monoid G] [MulSemiringAction G A]
    (u : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion u]
    (j : Spec (CommRingCat.of (FixedPoints.subring A G)) ⟶ X)
    (hq : u ≫ q = sp (FixedPoints.subring A G).subtype ≫ j)
    (πX : X ⟶ Base K) (hover : q ≫ πX = π ≫ sp (algebraMap (𝓞 K) (𝓞 L)))
    (i : 𝓞 K →+* FixedPoints.subring A G) (hi : j ≫ πX = sp i) : Detects v ψ i j := by
  let c := (FixedPoints.subring A G).subtype
  let d := algebraMap (𝓞 K) (𝓞 L)
  obtain ⟨f, hf⟩ := Spec.map_surjective (u ≫ π)
  have hu : u ≫ π = sp f.hom := hf.symm
  have hsm : Smooth (Spec.map f) := hf.symm ▸ (inferInstance : Smooth (u ≫ π))
  have hreg := regularScalars_of_flat (Flat.SpecMap_iff.mp (inferInstance : Flat (Spec.map f)))
  have hc : c.comp i = f.hom.comp d := by
    apply sp_inj
    rw [sp_comp, sp_comp, ← hi, ← hu, ← Category.assoc, ← hq, Category.assoc, hover,
      Category.assoc]
  have hreg' : RegularScalars (c.comp i) := by
    rw [hc]
    intro a ha
    exact hreg _ ((map_ne_zero_iff d (FaithfulSMul.algebraMap_injective _ _)).mpr ha)
  intro b hb
  apply (invariants_mem_map_iff i hreg' v.ne_bot b).mpr
  change c b ∈ v.asIdeal.map (c.comp i)
  rw [hc, ← Ideal.map_map]
  refine h.mem_on_affine u f.hom hu hreg (fun w _ ↦
    radical_map_of_smooth ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp hsm) _) (c b) ?_
  intro D _ e he
  have heq : (e.comp c).comp i = (e.comp f.hom).comp d := by
    rw [RingHom.comp_assoc, hc, RingHom.comp_assoc]
  have hev : Evaluates ψ (norm v) (v.asIdeal.map ((e.comp c).comp i)) (sp (e.comp c) ≫ j) := by
    rw [heq, ← Ideal.map_map, sp_comp, Category.assoc, ← hq, ← Category.assoc]
    exact he
  have hx := hb D (e.comp c) hev
  rw [heq, ← Ideal.map_map] at hx
  exact hx

omit [NumberField K] in
private lemma Detects.of_sameRange {u : Spec (CommRingCat.of A) ⟶ X} [IsOpenImmersion u]
    {i : 𝓞 K →+* A} (h : Detects v ψ i u)
    {j : Spec (CommRingCat.of R) ⟶ X} [IsOpenImmersion j] (hs : Set.range u = Set.range j)
    (πX : X ⟶ Base K) (hi : u ≫ πX = sp i) (l : 𝓞 K →+* R) (hl : j ≫ πX = sp l) :
    Detects v ψ l j := by
  let e := IsOpenImmersion.isoOfRangeEq u j hs
  obtain ⟨a, ha⟩ := Spec.map_surjective e.hom
  obtain ⟨b, hb⟩ := Spec.map_surjective e.inv
  have hau : sp a.hom ≫ j = u := by
    change Spec.map a ≫ j = u
    rw [ha]
    exact IsOpenImmersion.isoOfRangeEq_hom_fac ..
  have hbj : sp b.hom ≫ u = j := by
    change Spec.map b ≫ u = j
    rw [hb]
    exact IsOpenImmersion.isoOfRangeEq_inv_fac ..
  have ha' : a.hom.comp l = i := by
    apply sp_inj
    rw [sp_comp, ← hl, ← Category.assoc, hau, hi]
  have hb' : b.hom.comp i = l := by
    apply sp_inj
    rw [sp_comp, ← hi, ← Category.assoc, hbj, hl]
  have hba : b.hom.comp a.hom = RingHom.id R := by
    apply sp_inj
    rw [sp_comp]
    change Spec.map b ≫ Spec.map a = Spec.map (CommRingCat.ofHom (RingHom.id R))
    rw [ha, hb, e.inv_hom_id, CommRingCat.ofHom_id, Spec.map_id]
  intro x hx
  have hm : a.hom x ∈ v.asIdeal.map i := by
    apply h
    intro D _ g hg
    have ht := hx D (g.comp a.hom)
    rw [RingHom.comp_assoc, ha', sp_comp, Category.assoc, hau] at ht
    exact ht hg
  have hh := Ideal.mem_map_of_mem b.hom hm
  rw [Ideal.map_map, hb', ← RingHom.comp_apply, hba] at hh
  exact hh

/-- Pull back an arbitrary affine open of the quotient along the integral
projection. It is an invariant affine open, and its invariant chart has
exactly the original range by surjectivity of the projection. -/
theorem detects_quotient_open {G : Type*} [Group G] [Finite G] {σ : G →* Aut Y}
    (hσ : HasInvariantAffineCover σ) (π : Y ⟶ Base L) [Smooth π]
    (πX : quotient σ ⟶ Base K)
    (hover : projection σ hσ ≫ πX = π ≫ sp (algebraMap (𝓞 K) (𝓞 L)))
    (ψ : quotient σ ⟶ quotient σ) (v : Place K) (h : DenseLifts π (projection σ hσ) ψ v)
    (j : Spec (CommRingCat.of R) ⟶ quotient σ) [IsOpenImmersion j]
    (l : 𝓞 K →+* R) (hl : j ≫ πX = sp l) : Detects v ψ l j := by
  let U : InvariantAffineOpens σ :=
    ⟨projection σ hσ ⁻¹ᵁ j.opensRange, (isAffineOpen_opensRange j).preimage _, by
      rw [Scheme.Opens.isInvariant_iff]
      intro g
      rw [← Scheme.Hom.comp_preimage, asIso_hom_projection]⟩
  let := Scheme.sectionsMulSemiringAction σ U.property.2
  let k : Spec (CommRingCat.of (FixedPoints.subring Γ(Y, U.val) G)) ⟶ quotient σ := chartι σ U
  have : IsOpenImmersion k := inferInstanceAs (IsOpenImmersion (chartι σ U))
  have hs : Set.range k = Set.range j := by
    apply Set.preimage_injective.mpr (projection σ hσ).surjective
    exact congrArg (fun V : Y.Opens ↦ (V : Set Y)) (projection_preimage_opensRange_chartι hσ U)
  obtain ⟨i, hi⟩ := Spec.map_surjective (k ≫ πX)
  have hd := h.detects U.property.1.fromSpec k (fromSpec_projection hσ U) πX hover i.hom hi.symm
  exact hd.of_sameRange hs πX hi.symm l hl

/-- Frobenius on every test ring of the quotient. In particular the
comparison holds on nonreduced algebras at wildly ramified primes. -/
theorem frobeniusAt_quotient {G : Type*} [Group G] [Finite G] {σ : G →* Aut Y}
    (hσ : HasInvariantAffineCover σ) (π : Y ⟶ Base L) [Smooth π]
    (πX : quotient σ ⟶ Base K) [IsSeparated πX]
    (hover : projection σ hσ ≫ πX = π ≫ sp (algebraMap (𝓞 K) (𝓞 L)))
    (ψ : quotient σ ⟶ quotient σ) (v : Place K)
    (h : DenseLifts π (projection σ hσ) ψ v) : FrobeniusAt πX ψ v := by
  apply frobeniusAt_of_charts
  intro x
  obtain ⟨U, hU, hx, _⟩ := exists_isAffineOpen_mem_and_subset (show x ∈ ⊤ from trivial)
  obtain ⟨i, hi⟩ := Spec.map_surjective (hU.fromSpec ≫ πX)
  exact ⟨Γ(quotient σ, U), inferInstance, hU.fromSpec, inferInstance, hU.range_fromSpec.ge hx,
    i.hom, hi.symm, detects_quotient_open hσ π πX hover ψ v h hU.fromSpec i.hom hi.symm⟩

omit [NumberField K] [NumberField L] in
/-- For a descended operator the two evaluations in `liftSet` can be
computed entirely upstairs, at `P` and at its image under `f`. -/
theorem mem_liftSet_descEnd {G : Type*} [Group G] [Finite G] {σ : G →* Aut Y}
    (hσ : HasInvariantAffineCover σ) (f : Y ⟶ Y)
    (hf : ∀ g, (σ g).hom ≫ f ≫ projection σ hσ = f ≫ projection σ hσ)
    (π : Y ⟶ Base L) (v : Place K) (w : Place L)
    {D : Type} [CommRing D] [IsLocalRing D] (i : 𝓞 L →+* D) (hi : RegularScalars i)
    (P : Spec (CommRingCat.of D) ⟶ Y) (hP : P ≫ π = sp i)
    (hw : (PrimeSpectrum.comap i (closedPoint D)).asIdeal = w.asIdeal)
    {C : Type} [CommRing C] (u : Spec (CommRingCat.of C) ⟶ quotient σ) [IsOpenImmersion u]
    (a b : C →+* D) (ha : sp a ≫ u = P ≫ projection σ hσ)
    (hb : sp b ≫ u = P ≫ f ≫ projection σ hσ)
    (he : ∀ x, b x - (a x) ^ norm v ∈
      (v.asIdeal.map (algebraMap (𝓞 K) (𝓞 L))).map i) :
    P (closedPoint D) ∈ liftSet π (projection σ hσ) (descEnd hσ f hf) v w := by
  refine ⟨?_, D, inferInstance, inferInstance, i, P, hi, hP, rfl,
    C, inferInstance, u, inferInstance, a, b, ha, ?_, he⟩
  · change ((P ≫ π) (closedPoint D)).asIdeal = w.asIdeal
    rw [hP]
    exact hw
  · rw [Category.assoc, projection_descEnd, hb]

/-- In the proper case separation of the quotient follows by descent. -/
theorem frobeniusAt_descEnd {G : Type*} [Group G] [Finite G] {σ : G →* Aut Y}
    (hσ : HasInvariantAffineCover σ) (π : Y ⟶ Base L) [Smooth π] [IsProper π]
    (hπ : ∀ g, (σ g).hom ≫ π ≫ sp (algebraMap (𝓞 K) (𝓞 L)) =
      π ≫ sp (algebraMap (𝓞 K) (𝓞 L)))
    (f : Y ⟶ Y) (hf : ∀ g, (σ g).hom ≫ f ≫ projection σ hσ = f ≫ projection σ hσ)
    (v : Place K) (h : DenseLifts π (projection σ hσ) (descEnd hσ f hf) v) :
    FrobeniusAt (desc σ (π ≫ sp (algebraMap (𝓞 K) (𝓞 L))) hπ) (descEnd hσ f hf) v := by
  have : IsFinite (sp (algebraMap (𝓞 K) (𝓞 L))) :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  have := isProper_desc hσ (π ≫ sp (algebraMap (𝓞 K) (𝓞 L))) hπ
  exact frobeniusAt_quotient hσ π _ (projection_desc hσ _ hπ) _ v h

#print axioms radical_map_of_smooth
#print axioms DenseLifts.mem_on_affine
#print axioms DenseLifts.detects
#print axioms detects_quotient_open
#print axioms frobeniusAt_quotient
#print axioms mem_liftSet_descEnd
#print axioms frobeniusAt_descEnd
end TorsionFields.Geometry.CMModel.Wild
