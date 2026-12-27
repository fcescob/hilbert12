import Lib.Shimura.WeakNeron.TorsionPolarization.ConstantProjectiveMatrices
import Lib.Shimura.AbelianScheme.CubeDedekindUniqueness

/-! Finite avoidance for affine section loci, without any restriction on residue fields.
The unit-locus and tensor constructions are adapted from AxiomMath/erh-totally-real,
`New/Reduction/PhysicalCMIntegralTangents.lean` (c578e9b1b80b7d649bde82eb8f0ff02d176ae301).
-/
noncomputable section
namespace TorsionFields.Geometry.CMModel.AffineCover
open AlgebraicGeometry CategoryTheory New New.PointFn New.WeakNeron.TorsionPolarization
open scoped Classical
set_option maxHeartbeats 800000

/-- A section's unit locus has affine inclusion, even for a nontrivial line. -/
theorem sectionUnitLocus {X : Scheme.{0}} {I : Type} (L : LineBundle X I) {u : I → PointFn X}
    (hu : L.IsSection u) : ∃ W : X.Opens, IsAffineHom W.ι ∧ NonvanishingOn L u W := by
  choose r hr using fun j ↦ (hu.1 j).exists_ofSection
  let W := ⨆ j, X.basicOpen (r j)
  have eq (j : I) : W ⊓ L.opens j = X.basicOpen (r j) := by
    refine le_antisymm ?_ (le_inf (le_iSup (fun k ↦ X.basicOpen (r k)) j) (X.basicOpen_le _))
    intro x hx
    obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.mp hx.1
    let t := X.fromSpecStalk x
    have hj' := landsIn_fromSpecStalk hx.2
    have hk' := landsIn_fromSpecStalk ((X.basicOpen_le (r k)) hk)
    have unit := (landsIn_basicOpen hk' (r k)).mp (landsIn_fromSpecStalk hk)
    rw [hr k _ _ hk'] at unit
    have h : IsUnit (u j _ t) := (hu.2 j k _ t hj' hk') ▸ (L.isUnit_transition hj' hk').mul unit
    have inside := (landsIn_basicOpen hj' (r j)).mpr ((hr j _ _ hj').symm ▸ h)
    simpa only [landsIn_iff_mem, Scheme.fromSpecStalk_closedPoint] using inside
  refine ⟨W, ?_, fun j B t hj ↦ ?_⟩
  · refine isAffineHom_of_forall_exists_isAffineOpen _ fun x ↦ ?_
    obtain ⟨j, hj⟩ := L.isOpenCover.exists_mem x
    obtain ⟨V, aff, mem, sub⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens) hj
    refine ⟨V, mem, aff, ?_⟩
    rw [← W.ι.isAffineOpen_iff_of_isOpenImmersion, Scheme.Hom.image_preimage_eq_opensRange_inf,
      Scheme.Opens.opensRange_ι]
    have heq : W ⊓ V = X.basicOpen (CubePerf.rs X sub (r j)) := by
      rw [show X.basicOpen (CubePerf.rs X sub (r j)) = V ⊓ X.basicOpen (r j) from X.basicOpen_res ..,
        ← eq, inf_comm W (L.opens j), ← inf_assoc, inf_eq_left.mpr sub, inf_comm]
    rw [heq]
    exact aff.basicOpen _
  · rw [← hr j B t hj, ← landsIn_basicOpen hj, ← eq, landsIn_inf, and_iff_left hj]

variable {R : Type} [CommRing R] {X : Over (Spec (.of R))} {I J : Type}
  {L : LineBundle X.left I} {M : LineBundle X.left J} {U V W : X.left.Opens}

/-- A unit locus of an actual global section in the ERH convention. -/
def Cut (X : Over (Spec (.of R))) {I : Type} (L : LineBundle X.left I) (U : X.left.Opens) : Prop :=
  ∃ u : L.H0 R, NonvanishingOn L u.val U

theorem Cut.mul (hU : Cut X L U) (hV : Cut X M V) : Cut X (L.mul M) (U ⊓ V) := by
  obtain ⟨u, hu⟩ := hU
  obtain ⟨v, hv⟩ := hV
  let f (i : I × J) := u.val i.1 * v.val i.2
  have sec : f ∈ (L.mul M).H0 R := by
    refine ⟨⟨fun i ↦ (u.prop.1.1 i.1).mul (v.prop.1.1 i.2), fun i j B t hi hj ↦ ?_⟩,
      fun i B t ht ↦ ?_⟩
    · obtain ⟨hi₁,hi₂⟩ := landsIn_inf.mp hi
      obtain ⟨hj₁,hj₂⟩ := landsIn_inf.mp hj
      change u.val i.1 B t * v.val i.2 B t = (L.transition i.1 j.1 B t * M.transition i.2 j.2 B t) * _
      rw [u.prop.1.2 _ _ _ t hi₁ hj₁, v.prop.1.2 _ _ _ t hi₂ hj₂]
      change _ = _ * (u.val j.1 B t * v.val j.2 B t)
      ring
    · change u.val i.1 B t * v.val i.2 B t = 0
      by_cases h : LandsIn t (L.opens i.1)
      · exact mul_eq_zero_of_right _ (v.prop.2 _ _ _ (fun h' ↦ ht (landsIn_inf.mpr ⟨h,h'⟩)))
      · exact mul_eq_zero_of_left (u.prop.2 _ _ _ h) _
  refine ⟨⟨f,sec⟩,fun i B t h ↦ ?_⟩
  obtain ⟨h₁,h₂⟩ := landsIn_inf.mp h
  change LandsIn t (U ⊓ V) ↔ IsUnit (u.val i.1 B t * v.val i.2 B t)
  rw [landsIn_inf, IsUnit.mul_iff, hu _ _ _ h₁, hv _ _ _ h₂]

theorem Cut.sq (hU : Cut X L U) : Cut X (L.mul L) U := by simpa using hU.mul hU

theorem Cut.affineInf (hV : Cut X M V) (aff : IsAffineOpen U) : IsAffineOpen (U ⊓ V) := by
  obtain ⟨v,hv⟩ := hV
  obtain ⟨D,hD,cut⟩ := sectionUnitLocus M v.prop.1
  have he : V = D := by
    ext x
    change x ∈ V ↔ x ∈ D
    obtain ⟨i,hi⟩ := M.exists_landsIn (X.left.fromSpecStalk x)
    simpa only [landsIn_iff_mem, Scheme.fromSpecStalk_closedPoint] using
      (hv i _ _ hi).trans (cut i _ _ hi).symm
  rw [he, inf_comm, ← D.opensRange_ι, ← Scheme.Hom.image_preimage_eq_opensRange_inf]
  exact (aff.preimage D.ι).image_of_isOpenImmersion D.ι

/-- The sum has affine unit locus if both summands do: on `D(u+v)` the
functions `u/(u+v)` and `v/(u+v)` span the unit ideal. -/
private theorem affineSum {u v : L.H0 R}
    (hu : NonvanishingOn L u.val U) (hv : NonvanishingOn L v.val V)
    (hw : NonvanishingOn L (u+v).val W) (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    IsAffineOpen W := by
  let Y : Scheme := W
  let p := W.ι
  have frame : (L.pull p).IsFrame (fun i ↦ ((u+v).val i).pull p) := by
    refine ⟨(u+v).prop.1.pull _, fun i B t h ↦ (hw i _ _ (landsIn_preimage.mp h)).mp ?_⟩
    exact fun x _ ↦ (t x).property
  obtain ⟨c,hc⟩ := frame.exists_eq_mul (u.prop.1.pull p)
  have aff {s : L.H0 R} {D : X.left.Opens} (hs : NonvanishingOn L s.val D)
      (hd : IsAffineOpen D) (r : Γ(Y,⊤))
      (hr : ∀ i B (t : Spec B ⟶ Y), LandsIn t ((L.pull p).opens i) →
        s.val i B (t ≫ p) = ofSection r B t * (u+v).val i B (t ≫ p)) :
      IsAffineOpen (Y.basicOpen r) := by
    have e : Y.basicOpen r = p ⁻¹ᵁ D := by
      ext x
      let t := Y.fromSpecStalk x
      obtain ⟨i,hi⟩ := (L.pull p).exists_landsIn t
      have h : LandsIn t (Y.basicOpen r) ↔ LandsIn t (p ⁻¹ᵁ D) := by
        rw [landsIn_basicOpen landsIn_top, landsIn_preimage, hs i _ _ (landsIn_preimage.mp hi),
          hr i _ t hi, IsUnit.mul_iff]
        exact (and_iff_left (frame.2 i _ t hi)).symm
      change x ∈ Y.basicOpen r ↔ x ∈ p ⁻¹ᵁ D
      simpa only [t, landsIn_iff_mem, Scheme.fromSpecStalk_closedPoint] using h
    have cut : Cut X L W := ⟨u+v,hw⟩
    rw [e, ← p.isAffineOpen_iff_of_isOpenImmersion, Scheme.Hom.image_preimage_eq_opensRange_inf,
      show p.opensRange = W from W.opensRange_ι, inf_comm]
    exact cut.affineInf hd
  apply isAffine_of_isAffineOpen_basicOpen ({c, 1-c} : Set Γ(Y,⊤))
  · rw [Ideal.eq_top_iff_one]
    have h : (1-c) + c ∈ Ideal.span ({c, 1-c} : Set Γ(Y,⊤)) :=
      Ideal.add_mem _ (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
    rwa [sub_add_cancel] at h
  · rintro r (rfl | hr)
    · exact aff hu hU _ hc
    · rw [Set.mem_singleton_iff] at hr
      subst r
      apply aff hv hV
      intro i B t ht
      have eq : u.val i B (t ≫ p) = ofSection c B t * (u.val i B (t ≫ p) + v.val i B (t ≫ p)) :=
        hc i B t ht
      change _ = ofSection (1-c) B t * (u.val i B (t ≫ p) + v.val i B (t ≫ p))
      rw [ofSection_eq landsIn_top, map_sub, map_one, ← ofSection_eq landsIn_top, sub_mul, one_mul, ← eq]
      abel

private theorem cutSum (cu : Cut X L U) (cv : Cut X L V) (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    ∃ W : X.left.Opens, Cut X L W ∧ IsAffineOpen W ∧
      ∀ x : X.left, (x ∈ U ∨ x ∈ V) → x ∉ W → x ∈ U ∧ x ∈ V := by
  obtain ⟨u,hu⟩ := cu
  obtain ⟨v,hv⟩ := cv
  obtain ⟨W,_,hw⟩ := sectionUnitLocus L (u+v).prop.1
  refine ⟨W, ⟨_,hw⟩, affineSum hu hv hw hU hV, ?_⟩
  intro x hx hxW
  let t := X.left.fromSpecResidueField x
  obtain ⟨i,hi⟩ := L.exists_landsIn t
  have cut {s : L.H0 R} {D : X.left.Opens} (h : NonvanishingOn L s.val D) :
      x ∈ D ↔ s.val i _ t ≠ 0 := by
    rw [← isUnit_iff_ne_zero, ← h i _ _ hi, landsIn_iff_mem]
    exact Iff.of_eq (congrArg (fun y : X.left ↦ y ∈ D)
      (X.left.fromSpecResidueField_apply x (IsLocalRing.closedPoint _))).symm
  have hz : u.val i _ t + v.val i _ t = 0 := not_not.mp (mt (cut hw).mpr hxW)
  rw [cut hu, cut hv] at hx ⊢
  constructor
  · intro h
    rw [h,zero_add] at hz
    exact hx.elim (· h) (· hz)
  · intro h
    rw [h,add_zero] at hz
    exact hx.elim (· hz) (· h)

/-- If the sum fails at a point in the overlap, replace `(u,v)` by
`(u²,v(u+v))`. This removes that point from the overlap, keeps the union,
and cannot introduce any new overlap points. -/
private theorem merge (F : Finset X.left) (cu : Cut X L U) (cv : Cut X L V)
    (hu : IsAffineOpen U) (hv : IsAffineOpen V) (cover : ∀ x ∈ F, x ∈ U ∨ x ∈ V) :
    ∃ (J : Type) (M : LineBundle X.left J) (W : X.left.Opens),
      IsAffineOpen W ∧ Cut X M W ∧ (∀ x ∈ F, x ∈ W) ∧ (∀ D, Cut X L D → Cut X M D) := by
  generalize hn : (F.filter fun x ↦ x ∈ U ∧ x ∈ V).card = n
  induction n using Nat.strong_induction_on generalizing I L U V with
  | h n ih =>
    obtain ⟨W,cw,hw,h⟩ := cutSum cu cv hu hv
    by_cases hit : ∀ x ∈ F, x ∈ W
    · exact ⟨I,L,W,hw,cw,hit,fun _ h ↦ h⟩
    push Not at hit
    obtain ⟨x,hx,hxW⟩ := hit
    have cover' (y) (hy : y ∈ F) : y ∈ U ∨ y ∈ V ⊓ W := by
      by_cases hyW : y ∈ W
      · exact (cover y hy).imp_right fun hyV ↦ ⟨hyV,hyW⟩
      · exact Or.inl (h y (cover y hy) hyW).1
    have lt : (F.filter fun y ↦ y ∈ U ∧ y ∈ V ⊓ W).card < n := by
      rw [← hn]
      refine Finset.card_lt_card ⟨Finset.monotone_filter_right _ (fun y _ hy ↦ ⟨hy.1,hy.2.1⟩),?_⟩
      intro sub
      exact hxW (Finset.mem_filter.mp (sub (Finset.mem_filter.mpr ⟨hx,h x (cover x hx) hxW⟩))).2.2.2
    obtain ⟨J,M,D,hd,cd,hF,dom⟩ := ih _ lt cu.sq (cv.mul cw) hu (cw.affineInf hv) cover' rfl
    exact ⟨J,M,D,hd,cd,hF,fun D hD ↦ dom D hD.sq⟩

/-- A family of affine section loci of a *single* line containing all the
points separately gives one affine neighborhood of the entire finite set. -/
theorem affineOfCuts (F : Finset X.left) (hF : F.Nonempty) (L : LineBundle X.left I)
    (h : ∀ x ∈ F, ∃ U : X.left.Opens, x ∈ U ∧ IsAffineOpen U ∧ Cut X L U) :
    ∃ W : X.left.Opens, IsAffineOpen W ∧ ∀ x ∈ F, x ∈ W := by
  suffices ∃ (J : Type) (M : LineBundle X.left J) (W : X.left.Opens),
      IsAffineOpen W ∧ Cut X M W ∧ (∀ x ∈ F, x ∈ W) ∧ (∀ D, Cut X L D → Cut X M D) by
    obtain ⟨_,_,W,hw,_,hit,_⟩ := this
    exact ⟨W,hw,hit⟩
  induction F using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hF).elim
  | @insert a F _ ih =>
    obtain ⟨U,ha,hu,cu⟩ := h a (Finset.mem_insert_self ..)
    rcases F.eq_empty_or_nonempty with rfl | ne
    · exact ⟨I,L,U,hu,cu,by simpa,fun _ h ↦ h⟩
    obtain ⟨J,M,V,hv,cv,hit,dom⟩ := ih ne fun x hx ↦ h x (Finset.mem_insert_of_mem hx)
    obtain ⟨K,N,W,hw,cw,all,dom'⟩ := merge (insert a F) (dom U cu) cv hu hv fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact .inl ha
      · exact .inr (hit x hx)
    exact ⟨K,N,W,hw,cw,all,fun D hD ↦ dom' D (dom D hD)⟩

end TorsionFields.Geometry.CMModel.AffineCover
