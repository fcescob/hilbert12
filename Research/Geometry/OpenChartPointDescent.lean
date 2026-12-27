import Research.Geometry.OpenChartPoint
import Research.Geometry.OpenEqualizer

/-! Points over inverse primes of an ordinary chart. Each belongs to a finite
joint orbit, and its field of definition embeds in the field of evaluation.
No embedding of the entire coefficient field into `ℂ` is required. -/
noncomputable section
namespace TorsionFields.Geometry.Model.OpenChart
open AlgebraicGeometry CategoryTheory IsLocalRing ReturnComparison OpenDisk
open Rigidity.InverseSpectrum PrimeSpectrum

variable {K : Type} [Field K] [NumberField K] {Y : Model K} {v : Place K}
  {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [CharZero O] [IsAdicComplete (maximalIdeal O) O] {J : Type} [Fintype J]
  (C : Y.OpenChart v p O J) {t : PrimeSpectrum (R O J)} {F : Type} [Field F]

lemma image_iterate (t : PrimeSpectrum (R O J)) (n : ℕ) :
    C.image ((comap C.D.f)^[n] t) = Y.ψ (C.step ^ n) (C.image t) := by
  induction n with
  | zero => rw [pow_zero, Y.one]; rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', C.image_step, ih, pow_succ, Y.mul]
    rfl

lemma image_specializesAt [Algebra K F] (P : Y.Pt F) (hP : Y.tangentPoint P = C.image t) :
    Y.SpecializesAt v P := by
  refine ⟨C.q C.y, ?_, ?_⟩
  · have h : P.val ⟨⊥, inferInstance⟩ = C.image t :=
      (congrArg P.val (Subsingleton.elim _ (closedPoint F))).trans hP
    rw [h]
    exact C.image_specializes t
  · change (C.root ≫ Y.π) (closedPoint O) = _
    rw [C.root_over, C.center]

/-- The iterate landing on the origin has a genuine fixed evaluation, not just
an invariant support. Specialization puts this entire orbit in the open equalizer. -/
theorem preperiodic_image [Algebra K F] (ht : t ∈ inverseOrbit C.D.f (OpenDisk.origin O J))
    (P : Y.Pt F) (hP : Y.tangentPoint P = C.image t) :
    (Set.range fun b ↦ Y.act b P).Finite ∧
      ∃ L : IntermediateField K F, FiniteDimensional K L ∧ ∃ Q : Y.Pt L, Y.change L.val Q = P := by
  obtain ⟨n, hn⟩ := ht
  have hz : Y.tangentPoint (Y.act (C.step ^ n) P) = C.image (OpenDisk.origin O J) := by
    change Y.ψ (C.step ^ n) (Y.tangentPoint P) = _
    rw [hP, ← C.image_iterate, hn]
  refine Y.preperiodic_specializing (i := C.D.a * n) C.D.pos ?_ (C.image_specializesAt P hP)
  rw [pow_add, pow_mul, Y.act_mul]
  refine (C.image_fixed_iff C.prime _ hz).mpr fun u ↦ ?_
  change MvPowerSeries.constantCoeff ((C.endo C.prime).toRingHom u - u) = 0
  rw [C.endo_step, map_sub, C.D.f_center, sub_self]

/-- The scalar map at any inverse prime is injective, since scalars are fixed
under the return map and survive at the origin. -/
lemma residue_injective (ht : t ∈ inverseOrbit C.D.f (OpenDisk.origin O J)) :
    Function.Injective ((algebraMap (R O J) t.asIdeal.ResidueField).comp (algebraMap O (R O J))) := by
  obtain ⟨n, hn⟩ := ht
  apply (injective_iff_map_eq_zero _).mpr
  intro r hr
  have hs : (C.D.f ^ n) (MvPowerSeries.C r) = MvPowerSeries.C r := by
    rw [RingHom.coe_pow]
    exact Function.IsFixedPt.iterate (C.D.f_scalar r) n
  change algebraMap (R O J) t.asIdeal.ResidueField (MvPowerSeries.C r) = 0 at hr
  rw [← hs, Ideal.algebraMap_residueField_eq_zero] at hr
  change MvPowerSeries.C r ∈ (comap (C.D.f ^ n) t).asIdeal at hr
  rw [comap_pow, hn] at hr
  change MvPowerSeries.constantCoeff (MvPowerSeries.C r : R O J) = 0 at hr
  rwa [MvPowerSeries.constantCoeff_C] at hr

/-- Equip the evaluation field with the `K`-algebra structure dictated by the
chart, then descend inside that field. -/
private lemma descend_point (ht : t ∈ inverseOrbit C.D.f (OpenDisk.origin O J))
    (i : O →+* F) (hi : Function.Injective i) (P : Spec (.of F) ⟶ Y.X)
    (hπ : P ≫ Y.π = sp i ≫ sp C.j) (hP : P (closedPoint F) = C.image t) :
    ∃ (D : Type) (_ : Field D) (_ : NumberField D) (_ : Algebra K D)
      (Z : Y.Pt D) (e : D →+* F), P = sp e ≫ Z.val := by
  have hj : Function.Injective (i.comp C.j) := hi.comp C.inj
  let k : K →+* F := IsFractionRing.lift hj
  let := k.toAlgebra
  have h : P ≫ Y.π = genericMap K F := by
    rw [hπ, ← sp_comp]
    change sp _ = sp (k.comp _)
    exact congrArg sp (RingHom.ext fun x ↦ (IsFractionRing.lift_algebraMap hj x).symm)
  obtain ⟨L, hL, Z, hZ⟩ := (C.preperiodic_image ht ⟨P, h⟩ hP).2
  exact ⟨L, inferInstance, NumberField.of_module_finite K L, inferInstance, Z,
    L.val.toRingHom, (congrArg Subtype.val hZ).symm⟩

/-- Every inverse prime gives a complex point of the original model with the
prescribed underlying scheme point. -/
theorem exists_point_image [Algebra K ℂ] (ht : t ∈ inverseOrbit C.D.f (OpenDisk.origin O J)) :
    ∃ P : Y.Pt ℂ, Y.tangentPoint P = C.image t := by
  have h := C.image_residue t
  obtain ⟨D, _, _, _, Z, e, he⟩ := C.descend_point ht _ (C.residue_injective ht) _ (by
    rw [Category.assoc, Category.assoc, C.pb.w, ← Category.assoc C.chart.formalPoint,
      C.chart.formalPoint_over, ← Category.assoc, ← sp_comp]) h
  rw [he] at h
  refine ⟨Y.change IsAlgClosed.lift Z, ?_⟩
  rw [Y.tangentPoint_change]
  exact (congrArg Z.val (comap_closedPoint e)).symm.trans h

lemma root_image (i : O →+* F) (hi : Function.Injective i) :
    (sp i ≫ C.root) (closedPoint F) = C.image (OpenDisk.origin O J) := by
  let e := i.comp (MvPowerSeries.constantCoeff : R O J →+* O)
  have he : sp e (closedPoint F) = OpenDisk.origin O J := by
    apply PrimeSpectrum.ext
    change Ideal.comap e (maximalIdeal F) = _
    rw [maximalIdeal_eq_bot]
    exact RingHom.ker_comp_of_injective _ hi
  have h : sp e ≫ C.chart.formalPoint ≫ C.q = sp i ≫ C.root := by
    unfold e
    rw [sp_comp, Category.assoc, ← Category.assoc _ C.chart.formalPoint,
      C.chart.constantCoeff_formalPoint C.section_eq rfl C.origin]
  rw [← h]
  exact congrArg (C.chart.formalPoint ≫ C.q) he

/-- The centre itself descends compatibly with any embedding of the coefficients. -/
theorem root_descends (i : O →+* F) (hi : Function.Injective i) :
    ∃ (D : Type) (_ : Field D) (_ : NumberField D) (_ : Algebra K D)
      (Z : Y.Pt D) (e : D →+* F), sp i ≫ C.root = sp e ≫ Z.val :=
  C.descend_point ⟨0, rfl⟩ i hi _ (by rw [Category.assoc, C.root_over]) (C.root_image i hi)

#print axioms image_iterate
#print axioms image_specializesAt
#print axioms preperiodic_image
#print axioms residue_injective
#print axioms exists_point_image
#print axioms root_image
#print axioms root_descends
end TorsionFields.Geometry.Model.OpenChart
