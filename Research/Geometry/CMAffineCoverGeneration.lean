import Research.Geometry.CMAffineCoverSections
import Lib.Shimura.AbelianScheme.TotalSpaceIntegral

/-! Generating the square of any effective line on an abelian scheme over a
Dedekind domain. The primitive-section conversion is adapted from
AxiomMath/erh-totally-real, `New/Reduction/PhysicalCMIntegralTangents.lean`
(c578e9b1b80b7d649bde82eb8f0ff02d176ae301). -/
noncomputable section
namespace TorsionFields.Geometry.CMModel.AffineCover
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits New New.PointFn
open New.WeakNeron.TorsionPolarization New.CubePerf New.Variety
open scoped Classical
set_option maxHeartbeats 1000000

variable {R S : Type} [CommRing R] [CommRing S] {I J : Type}
  {A : Over (Spec (.of R))} {B : Over (Spec (.of S))} {L : LineBundle A.left I}
  {U : A.left.Opens}

theorem Cut.pull (hu : Cut A L U) (B : Over (Spec (.of S))) (π : B.left ⟶ A.left) :
    Cut B (L.pull π) (π ⁻¹ᵁ U) := by
  obtain ⟨u,h⟩ := hu
  exact ⟨⟨fun i ↦ (u.val i).pull π, u.prop.1.pull π, fun i _ t ht ↦ u.prop.2 i _ (t ≫ π) ht⟩,
    fun i C y hy ↦ landsIn_preimage.trans (h i C (y ≫ π) (landsIn_preimage.mp hy))⟩

private theorem Cut.ofPic {M : LineBundle A.left J} (h : Cut A M U)
    (eq : L.picClass = M.picClass) : Cut A L U := by
  obtain ⟨u,cut⟩ := h
  obtain ⟨φ, f, unit, read⟩ := exists_isSectionLift (X := A) (N := L) (L := M)
    (𝟙 A) (by simpa using eq)
  obtain ⟨V, _, cutV⟩ := sectionUnitLocus L (φ u).prop.1
  suffices V = U by exact ⟨φ u, this ▸ cutV⟩
  ext x
  let y := A.left.fromSpecStalk x
  obtain ⟨i, hi⟩ := L.exists_landsIn y
  obtain ⟨j, hj⟩ := M.exists_landsIn y
  have val := read u i j _ y hi (by simpa using hj)
  simp only [Over.id_left, Category.comp_id] at val
  have hunit := unit.2 (i,j) _ y (landsIn_inf.mpr ⟨hi, by simpa using hj⟩)
  have equiv : LandsIn y V ↔ LandsIn y U := by
    rw [cutV i _ y hi, cut j _ y hj, val, IsUnit.mul_iff, and_iff_right hunit]
  simpa [y, landsIn_iff_mem] using equiv

/-- Generation at a point descends along a flat affine base change. Only
one point above the target point need be hit. -/
private theorem descend [CompactSpace A.left] [QuasiSeparatedSpace A.left]
    {π : B.left ⟶ A.left} {b : Spec (.of S) ⟶ Spec (.of R)} [hb : Flat b]
    (sq : IsPullback π B.hom A.hom b) {V : B.left.Opens} (hV : Cut B (L.pull π) V)
    {z : B.left} (hz : z ∈ V) : ∃ U : A.left.Opens, Cut A L U ∧ π z ∈ U := by
  obtain ⟨g,rfl⟩ := Spec.map_surjective b
  obtain ⟨t,cut⟩ := hV
  let y := B.left.fromSpecResidueField z
  obtain ⟨i,hi⟩ := (L.pull π).exists_landsIn y
  have h : LandsIn y V := landsIn_iff_mem.mpr (by
    exact (congrArg (fun w : B.left ↦ w ∈ V)
      (B.left.fromSpecResidueField_apply z (IsLocalRing.closedPoint _))).mpr hz)
  have nz := ((cut i _ y hi).mp h).ne_zero
  obtain ⟨n,c,u,reads⟩ := DedekindUniq.exists_sum_sections_of_flat g.hom
    (Flat.SpecMap_iff.mp hb) A B π sq L t
  obtain ⟨a,ha⟩ : ∃ a, (u a).val i _ (y ≫ π) ≠ 0 := by
    by_contra! hz
    exact nz ((reads i _ y hi).trans (Finset.sum_eq_zero fun a _ ↦ by rw [hz a,mul_zero]))
  obtain ⟨U,_,cutU⟩ := sectionUnitLocus L (u a).prop.1
  have contains : LandsIn (y ≫ π) U := (cutU i _ _ (landsIn_preimage.mp hi)).mpr ha.isUnit
  exact ⟨U,⟨_,cutU⟩,(congrArg (fun w : B.left ↦ π w ∈ U)
    (B.left.fromSpecResidueField_apply z (IsLocalRing.closedPoint _))).mp
    (landsIn_iff_mem.mp contains)⟩

/-- Divide out the vertical multiplicity on the DVR model. -/
private theorem primitive [IsDomain R] [IsDiscreteValuationRing R] [IsAbelianScheme A]
    (cu : Cut A L U) (hne : (U : Set A.left).Nonempty) :
    ∃ (V : A.left.Opens) (x : A.left), Cut A L V ∧ x ∈ V ∧ A.hom x = IsLocalRing.closedPoint R := by
  let ρ := IsLocalRing.residue R
  let Z := (Over.pullback (specMap ρ)).obj A
  let π := pullback.fst A.hom (specMap ρ)
  have : IsIntegral Z.left := IsAbelianScheme.isIntegral_over_field Z
  have : IsIntegral A.left := isIntegral_left_of_isAbelianScheme A
  obtain ⟨v,hv⟩ := cu
  choose c hc using fun j ↦ (v.prop.1.1 j).exists_ofSection
  let t : Sec L := ⟨c, fun j k ↦ eq_of_ofSection_eq fun B x hx ↦ by
    obtain ⟨hj, hk⟩ := landsIn_inf.mp hx
    simpa only [rs, ofSection_map _ _ hx, map_mul, Pi.mul_apply, ofSection_transUnit L j k hx,
      hc j B x hj, hc k B x hk] using v.prop.1.2 j k B x hj hk⟩
  obtain ⟨x,hx⟩ := hne
  obtain ⟨b, hb⟩ := L.exists_landsIn (A.left.fromSpecStalk x)
  have nz : t.f b ≠ 0 := by
    intro eq
    have h := (hv b _ _ hb).mp (landsIn_fromSpecStalk hx)
    rw [← hc b _ _ hb, show c b = 0 from eq, map_zero] at h
    exact h.ne_zero rfl
  have cart : IsPullback π Z.hom A.hom (specMap ρ) := IsPullback.of_hasPullback ..
  obtain ⟨u,a,ha⟩ := DvrExt.exists_section_unit_at_generic_special cart L t nz
  let w : L.H0 R := ⟨fun j ↦ ofSection (u.f j),
    ⟨fun _ ↦ isRegularOn_ofSection _, fun j k B x hj hk ↦ by
      have hx := landsIn_inf.mpr ⟨hj, hk⟩
      have eq := congrArg (fun r ↦ ofSection r B x) (u.compat j k)
      simpa only [rs, ofSection_map _ _ hx, map_mul, Pi.mul_apply, ofSection_transUnit L j k hx] using eq⟩,
    fun _ _ _ h ↦ ofSection_eq_zero h _⟩
  obtain ⟨V,_,cut⟩ := sectionUnitLocus L w.prop.1
  let z := genericPoint Z.left
  change π z ∈ A.left.basicOpen (u.f a) at ha
  refine ⟨V,π z,⟨w,cut⟩,?_,?_⟩
  · have h := landsIn_fromSpecStalk (A.left.basicOpen_le _ ha)
    have hit := (cut a _ _ h).mpr ((landsIn_basicOpen h _).mp (landsIn_fromSpecStalk ha))
    simpa only [landsIn_iff_mem,Scheme.fromSpecStalk_closedPoint] using hit
  · rw [← Scheme.Hom.comp_apply, cart.w, Scheme.Hom.comp_apply]
    change PrimeSpectrum.comap ρ (Z.hom z) = _
    ext r
    change ρ r ∈ (Z.hom z).asIdeal ↔ r ∈ IsLocalRing.maximalIdeal R
    rw [show (Z.hom z).asIdeal = ⊥ from @Ideal.eq_bot_of_prime _ _ _ (Z.hom z).isPrime,
      Ideal.mem_bot]
    exact IsLocalRing.residue_eq_zero_iff r

variable [IsDedekindDomain R] [IsAbelianScheme A]

/-- A nonzero global section need not survive at a specified fibre; a
possibly different section of the same line does. -/
private theorem meetsFibre (cu : Cut A L U) (hne : (U : Set A.left).Nonempty)
    (p : PrimeSpectrum R) : ∃ (V : A.left.Opens) (x : A.left), Cut A L V ∧ x ∈ V ∧ A.hom x = p := by
  by_cases hp : p.asIdeal = ⊥
  · obtain ⟨x,hx⟩ := hne
    have spec : p ⤳ A.hom x := (PrimeSpectrum.le_iff_specializes _ _).mp (show p.asIdeal ≤ _ by
      rw [hp]; exact bot_le)
    obtain ⟨y,hy,he⟩ := Flat.generalizingMap A.hom spec
    exact ⟨U,y,cu,hy.mem_open U.isOpen hx,he⟩
  have : CompactSpace A.left := QuasiCompact.compactSpace_of_compactSpace A.hom
  have : QuasiSeparatedSpace A.left := (quasiSeparated_iff_quasiSeparatedSpace A.hom).mp inferInstance
  let T := Localization.AtPrime p.asIdeal
  have : IsDiscreteValuationRing T := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R hp T
  let b := specMap (algebraMap R T)
  have : Flat b := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr (inferInstanceAs (Module.Flat R T)))
  let B := (Over.pullback b).obj A
  let π : B.left ⟶ A.left := pullback.fst A.hom b
  have sq : IsPullback π B.hom A.hom b := IsPullback.of_hasPullback ..
  have nonempty : ((π ⁻¹ᵁ U) : Set B.left).Nonempty := by
    obtain ⟨x,hx⟩ := hne
    let q : PrimeSpectrum T := ⟨⊥, inferInstance⟩
    have spec : b q ⤳ A.hom x := by
      apply (PrimeSpectrum.le_iff_specializes _ _).mp
      change Ideal.comap (algebraMap R T) ⊥ ≤ _
      rw [Ideal.comap_bot_of_injective _ (IsLocalization.injective T p.asIdeal.primeCompl_le_nonZeroDivisors)]
      exact bot_le
    obtain ⟨y,hy,he⟩ := Flat.generalizingMap A.hom spec
    obtain ⟨z,hz,-⟩ := Scheme.Pullback.exists_preimage_pullback (f := A.hom) (g := b) y q he
    exact ⟨z,show π z ∈ U from hz.symm ▸ hy.mem_open U.isOpen hx⟩
  obtain ⟨V,z,cv,hz,he⟩ := primitive (cu.pull B π) nonempty
  obtain ⟨W,cw,hw⟩ := descend sq cv hz
  refine ⟨W,π z,cw,hw,?_⟩
  rw [← Scheme.Hom.comp_apply, sq.w, Scheme.Hom.comp_apply, he]
  exact PrimeSpectrum.ext (IsLocalization.AtPrime.under_maximalIdeal T p.asIdeal)

open MonoidalCategory CartesianMonoidalCategory AddGrpObj

omit [IsDedekindDomain R] in
/-- In the fibre over `κ(x)`, translation by the given point and its
composition with inversion both carry the generic point into any nonempty
open. The translating point itself need not lift over the original base. -/
private theorem movingPair (x : A.left) (V : A.left.Opens) (v : A.left) (hv : v ∈ V)
    (he : A.hom v = A.hom x) :
    ∃ (T : Over (Spec (.of R))) (a b : T ⟶ A) (z : T.left),
      a.left z = x ∧ (a+b).left z ∈ V ∧ (a + -b).left z ∈ V := by
  let u := A.left.fromSpecResidueField x
  let f := u ≫ A.hom
  let Y := (Over.pullback f).obj A
  let T := (Over.map f).obj Y
  let b : T ⟶ A := (Over.mapPullbackAdj f).counit.app A
  let bc := isGroupBaseChange_counit (A := A) (O := ℤ) f
  let q : 𝟙_ _ ⟶ Y := bc.pointEquiv.symm (Over.homMk u (by simp [f]))
  let a := bc.pointEquiv (toUnit Y ≫ q)
  have eq : q.left ≫ b.left = u := congrArg CommaMorphism.left
    ((bc.pointEquiv (T := 𝟙_ _)).apply_symm_apply (Over.homMk u (by simp [f])))
  have ha : a.left = (toUnit Y).left ≫ u := by
    change ((toUnit Y).left ≫ q.left) ≫ b.left = _
    rw [Category.assoc,eq]
  have : IsIntegral Y.left := @IsAbelianScheme.isIntegral_over_field
    (A.left.residueField x) _ Y (inferInstanceAs (IsAbelianScheme Y))
  let z := genericPoint Y.left
  have image (g : Y ⟶ Y) [IsIso g] : (bc.pointEquiv g).left z ∈ V := by
    let s := IsLocalRing.closedPoint (A.left.residueField x)
    have hs : A.hom v = f s := he.trans
      (congrArg A.hom (A.left.fromSpecResidueField_apply x s).symm)
    obtain ⟨y,hy,_⟩ := Scheme.Pullback.exists_preimage_pullback (f := A.hom) (g := f) v s hs
    obtain ⟨w,hw⟩ := g.left.surjective y
    have hit : w ∈ (bc.pointEquiv g).left ⁻¹ᵁ V := by
      change b.left (g.left w) ∈ V
      rw [hw, show b.left y = v from hy]
      exact hv
    exact RationalUnits.genericPoint_mem (X := Y.left) (U := (bc.pointEquiv g).left ⁻¹ᵁ V) hit
  have hid : bc.pointEquiv (𝟙 Y) = b := by simp [IsGroupBaseChange.pointEquiv_apply,b]
  refine ⟨T,a,b,z,?_,?_,?_⟩
  · rw [ha, Scheme.Hom.comp_apply]
    exact A.left.fromSpecResidueField_apply x _
  · have h := image (translation q)
    rwa [translation,map_add,hid,add_comm] at h
  · have invInv : (-𝟙 Y) ≫ (-𝟙 Y) = 𝟙 Y := by
      rw [comp_neg, Category.comp_id]
      exact _root_.neg_neg (𝟙 Y)
    have hn : IsIso (-𝟙 Y) := ⟨-𝟙 Y,invInv,invInv⟩
    have h := image ((-𝟙 Y) ≫ translation q)
    simpa only [translation,comp_add,Category.comp_id,← Category.assoc,
      SemiCartesianMonoidalCategory.comp_toUnit,map_add,map_neg,hid,add_comm] using h

private theorem cube (c : Pic A.left) : c.CubeLaw := by
  let K := AlgebraicClosure (FractionRing R)
  have inj : Function.Injective (algebraMap R K) :=
    (algebraMap (FractionRing R) K).injective.comp (IsFractionRing.injective R (FractionRing R))
  exact Pic.CubeLaw.of_pull_fibre (algebraMap R K) inj
    (field_cube_of_constantProjectiveSectionMatrix constantProjectiveSectionMatrix K _ _)

/-- The two opposite translates of the line multiply to its square. The
correction terms are pulled back from a local scheme, hence trivial. -/
private theorem translateClass {S : CommRingCat} [IsLocalRing S]
    {C : Over (Spec (.of R))} {f : Spec S ⟶ Spec (.of R)} (d : C ⟶ A)
    (η : C ⟶ Over.mk f) (o : Over.mk f ⟶ A) (c : Pic A.left) :
    (c + c).pull d.left = c.pull (d + η ≫ o).left + c.pull (d + -(η ≫ o)).left := by
  have hc (p : Over.mk f ⟶ A) : c.atPoint (η ≫ p) = 0 := by
    rw [Pic.atPoint, Over.comp_left, Pic.pull_comp, Pic.eq_zero_of_isLocalRing (c.pull p.left), map_zero]
  have h := cube c d (η ≫ o) (-(η ≫ o))
  rw [add_neg_cancel_right,add_neg_cancel,hc o,← comp_neg,hc (-o)] at h
  have hzero := hc 0
  rw [AddMonObj.comp_zero] at hzero
  rw [hzero,comp_neg] at h
  rw [map_add]
  simpa only [Pic.atPoint,add_zero] using h

/-- The square of any effective line is generated at every point. We use the
flat stalk at the moving point, not a simultaneous extension of the residue
fields or a projective embedding of the model. -/
theorem generatedSquare (cu : Cut A L U) (hne : (U : Set A.left).Nonempty) (x : A.left) :
    ∃ W : A.left.Opens, Cut A (L.mul L) W ∧ x ∈ W := by
  obtain ⟨V,v,cv,hv,he⟩ := meetsFibre cu hne (A.hom x)
  obtain ⟨T,a,b,z,hx,hp,hm⟩ := movingPair x V v hv he
  let σ := T.left.fromSpecResidueField z
  let t : Over.mk (σ ≫ T.hom) ⟶ T := Over.homMk σ
  let y := σ ≫ b.left
  let j := Spec.map (Scheme.stalkClosedPointTo y)
  let π := A.left.fromSpecStalk (y (IsLocalRing.closedPoint _))
  have eq : j ≫ π = y := Scheme.Spec_stalkClosedPointTo_fromSpecStalk y
  let f := π ≫ A.hom
  have hf : Flat f := Flat.comp π A.hom
  let Y := (Over.pullback f).obj A
  let C := (Over.map f).obj Y
  let d : C ⟶ A := (Over.mapPullbackAdj f).counit.app A
  let η : C ⟶ Over.mk f := Over.homMk Y.hom
  let o : Over.mk f ⟶ A := Over.homMk π
  have jf : j ≫ f = σ ≫ T.hom := by
    dsimp only [f]
    rw [← Category.assoc,eq]
    simp only [y,Category.assoc,b.w]
  let q : Spec (T.left.residueField z) ⟶ Y.left :=
    pullback.lift (σ ≫ a.left) j (by rw [jf,Category.assoc,a.w])
  have qη : q ≫ Y.hom = j := pullback.lift_snd ..
  let r : Over.mk (σ ≫ T.hom) ⟶ C := Over.homMk q (by
    change q ≫ Y.hom ≫ f = _
    rw [← Category.assoc,qη,jf]
    rfl)
  have rd : r ≫ d = t ≫ a := Over.OverMorphism.ext (pullback.lift_fst ..)
  have ro : r ≫ η ≫ o = t ≫ b := by
    apply Over.OverMorphism.ext
    change q ≫ Y.hom ≫ π = y
    rw [← Category.assoc,qη,eq]
  have ct := (cv.pull Y (d + η ≫ o).left).mul (cv.pull Y (d + -(η ≫ o)).left)
  have cut := ct.ofPic (A := Y) (L := (L.mul L).pull d.left) (translateClass d η o L.picClass)
  let s := IsLocalRing.closedPoint (T.left.residueField z)
  have val : σ s = z := T.left.fromSpecResidueField_apply z s
  have value (w : C ⟶ A) (w' : T ⟶ A) (h : r ≫ w = t ≫ w') :
      w.left (q s) = w'.left z := by
    change (r ≫ w).left s = _
    rw [h]
    exact congrArg w'.left val
  have : CompactSpace A.left := QuasiCompact.compactSpace_of_compactSpace A.hom
  have : QuasiSeparatedSpace A.left := (quasiSeparated_iff_quasiSeparatedSpace A.hom).mp inferInstance
  have sq : IsPullback d.left Y.hom A.hom f := IsPullback.of_hasPullback ..
  obtain ⟨W,cw,hw⟩ := descend (B := Y) (b := f) (hb := hf) sq cut (z := q s) (by
    constructor
    · change (d + η ≫ o).left (q s) ∈ V
      rw [value (d + η ≫ o) (a+b) (by rw [comp_add,rd,ro,comp_add])]
      exact hp
    · change (d + -(η ≫ o)).left (q s) ∈ V
      rw [value (d + -(η ≫ o)) (a + -b) (by rw [comp_add,comp_neg,rd,ro,comp_add,comp_neg])]
      exact hm)
  exact ⟨W,cw,(value d a rd).trans hx ▸ hw⟩

end TorsionFields.Geometry.CMModel.AffineCover
