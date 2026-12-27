import Lib.Shimura.AbelianScheme.CMRationalDivisionPoints
import Lib.Shimura.AbelianScheme.Pairings
import Lib.Shimura.WeakNeron.Group.LocalPoints
import Lib.Shimura.WeakNeron.ProperTorsion.ClosedDimension

/-! Prime-to-residue-characteristic specialization for marked abelian schemes.
Properness identifies generic points with integral sections. On torsion of
unit order the other restriction is bijective by étaleness and Hensel lifting.
The valuation-ring Hensel argument follows ERH's `EtaleKernelSections`. -/

noncomputable section
namespace TorsionFields.Geometry.CMModel
open AlgebraicGeometry CategoryTheory New IsLocalRing
open MonoidalCategory CartesianMonoidalCategory

variable {T : Type} [Field T] {V : ValuationSubring T}

private theorem dense_generic (V : ValuationSubring T) : DenseRange (specMap V.subtype) :=
  (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr
    (by rw [(RingHom.injective_iff_ker_eq_bot _).mp Subtype.val_injective]; exact bot_le)

/-- The generic fibre is connected and dense since the structure map is open. -/
theorem exists_relativeDimension_valuation [IsAlgClosed T] (A : Over (Spec (.of V)))
    [IsAbelianScheme A] : ∃ d, SmoothOfRelativeDimension d A.hom := by
  let b := specMap V.subtype
  have dp : DenseRange (Limits.pullback.fst A.hom b) := by
    rw [DenseRange, Scheme.Pullback.range_fst]
    exact Dense.preimage (dense_generic V) A.hom.isOpenMap
  have : PreconnectedSpace ↥(Limits.pullback A.hom b) :=
    inferInstanceAs (PreconnectedSpace ((Over.pullback b).obj A).left)
  have := dp.preconnectedSpace (Limits.pullback.fst A.hom b).continuous
  exact WeakNeron.ProperTorsion.exists_dim_of_preconnected A.hom
    ((0 : 𝟙_ _ ⟶ A).left (closedPoint V))

/-- Over an algebraically closed fraction field every monic polynomial splits
in the valuation ring itself, so every root modulo its maximal ideal lifts. -/
theorem henselian_valuationSubring [IsAlgClosed T] (V : ValuationSubring T) :
    HenselianLocalRing V := by
  constructor
  intro f hf x hx _
  have splits : f.Splits :=
    (IsAlgClosed.splits (f.map (algebraMap V T))).of_splits_map_of_injective
      Subtype.val_injective fun a ha ↦ IsIntegrallyClosed.algebraMap_eq_of_integral
        ⟨f, hf, (Polynomial.eval₂_eq_eval_map _).trans (Polynomial.isRoot_of_mem_roots ha)⟩
  have ne := (hf.map (residue V)).ne_zero
  have mem : residue V x ∈ (f.map (residue V)).roots := (Polynomial.mem_roots ne).mpr (by
    rwa [Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_at_apply, residue_eq_zero_iff])
  rw [splits.roots_map_of_ne_zero ne] at mem
  obtain ⟨y, hy, e⟩ := Multiset.mem_map.mp mem
  exact ⟨y, Polynomial.isRoot_of_mem_roots hy, (residue_eq_zero_iff _).mp (by rw [map_sub, e, sub_self])⟩

variable {O : Type} [CommRing O]
  {A : Over (Spec (.of V))} [IsAbelianScheme A] [ModuleObj O A]
  {X : Over (Spec (.of T))} [AddObj X] [ModuleObj O X]
  {Y : Over (Spec (.of (ResidueField V)))} [AddObj Y] [ModuleObj O Y]
  {π : (Over.map (specMap V.subtype)).obj X ⟶ A}
  {ρ : (Over.map (specMap (residue V))).obj Y ⟶ A}
  (hX : IsGroupBaseChange (R := O) (specMap V.subtype) π)
  (hY : IsGroupBaseChange (R := O) (specMap (residue V)) ρ)

/-- Integral sections and generic points are identified by restriction. -/
def genericSectionEquiv : (𝟙_ _ ⟶ A) ≃ₗ[O] (𝟙_ _ ⟶ X) := by
  refine LinearEquiv.ofBijective hX.pullSection ⟨fun u v huv ↦ ?_, fun x ↦ ?_⟩
  · have : IsDominant (specMap V.subtype) := ⟨dense_generic V⟩
    have : IsReduced (𝟙_ (Over (Spec (.of V)))).left :=
      inferInstanceAs (IsReduced (Spec (.of V)))
    have he : specMap V.subtype ≫ u.left = specMap V.subtype ≫ v.left := by
      rw [← hX.pullSection_comp, ← hX.pullSection_comp, huv]
    exact Over.OverMorphism.ext (ext_of_isDominant_of_isSeparated A.hom
      (u.w.trans v.w.symm) (specMap V.subtype) he)
  · let sq : ValuativeCommSq A.hom := {
      R := V, K := T, i₁ := x.left ≫ π.left, i₂ := 𝟙 _
      commSq := ⟨by
        change (x.left ≫ π.left) ≫ A.hom = specMap V.subtype ≫ 𝟙 _
        simp⟩ }
    have ex := (UniversallyClosed.eq_valuativeCriterion.le _ _ A.hom inferInstance).1
    obtain ⟨⟨u, hu, hw⟩⟩ : sq.commSq.HasLift := ex sq
    let z : 𝟙_ _ ⟶ A := Over.homMk u hw
    refine ⟨z, hX.pointEquiv.injective (Over.OverMorphism.ext ?_)⟩
    change (hX.pullSection z).left ≫ π.left = x.left ≫ π.left
    rw [hX.pullSection_comp]
    exact hu

theorem genericSectionEquiv_apply (z : 𝟙_ _ ⟶ A) :
    genericSectionEquiv hX z = hX.pullSection z := rfl

/-- The chosen integral section actually extends the given point. -/
theorem genericSectionEquiv_symm_comp (x : 𝟙_ _ ⟶ X) :
    specMap V.subtype ≫ ((genericSectionEquiv hX).symm x).left = x.left ≫ π.left := by
  rw [← hX.pullSection_comp, ← genericSectionEquiv_apply, LinearEquiv.apply_symm_apply]

/-- Reduction on all points, linear for the full marked order. -/
def specializePoint : (𝟙_ _ ⟶ X) →ₗ[O] (𝟙_ _ ⟶ Y) :=
  hY.pullSection ∘ₗ (genericSectionEquiv hX).symm.toLinearMap

theorem specializePoint_pullSection (z : 𝟙_ _ ⟶ A) :
    specializePoint hX hY (hX.pullSection z) = hY.pullSection z := by
  change hY.pullSection ((genericSectionEquiv hX).symm (genericSectionEquiv hX z)) = _
  rw [LinearEquiv.symm_apply_apply]

theorem specializePoint_comp (x : 𝟙_ _ ⟶ X) :
    (specializePoint hX hY x).left ≫ ρ.left =
      specMap (residue V) ≫ ((genericSectionEquiv hX).symm x).left :=
  hY.pullSection_comp _

private theorem pullSection_natural {S S' : Scheme} {b : S' ⟶ S}
    {B C : Over S} [AddObj B] [AddObj C] [ModuleObj O B] [ModuleObj O C]
    {B' C' : Over S'} [AddObj B'] [AddObj C'] [ModuleObj O B'] [ModuleObj O C']
    {q : (Over.map b).obj B' ⟶ B} {r : (Over.map b).obj C' ⟶ C}
    (hB : IsGroupBaseChange (R := O) b q) (hC : IsGroupBaseChange (R := O) b r)
    {f : B ⟶ C} {g : B' ⟶ C'} (comm : g.left ≫ r.left = q.left ≫ f.left)
    (z : 𝟙_ _ ⟶ B) : hC.pullSection (z ≫ f) = hB.pullSection z ≫ g := by
  apply hC.pointEquiv.injective
  apply Over.OverMorphism.ext
  change (hC.pullSection (z ≫ f)).left ≫ r.left = ((hB.pullSection z).left ≫ g.left) ≫ r.left
  rw [hC.pullSection_comp, Over.comp_left, Category.assoc, comm, hB.pullSection_comp_assoc]

/-- Specialization commutes with every morphism extending over the valuation ring. -/
theorem specializePoint_natural
    {B : Over (Spec (.of V))} [IsAbelianScheme B] [ModuleObj O B]
    {X' : Over (Spec (.of T))} [AddObj X'] [ModuleObj O X']
    {Y' : Over (Spec (.of (ResidueField V)))} [AddObj Y'] [ModuleObj O Y']
    {π' : (Over.map (specMap V.subtype)).obj X' ⟶ B}
    {ρ' : (Over.map (specMap (residue V))).obj Y' ⟶ B}
    (hX' : IsGroupBaseChange (R := O) (specMap V.subtype) π')
    (hY' : IsGroupBaseChange (R := O) (specMap (residue V)) ρ')
    {f : A ⟶ B} {g : X ⟶ X'} {s : Y ⟶ Y'}
    (gen : g.left ≫ π'.left = π.left ≫ f.left) (red : s.left ≫ ρ'.left = ρ.left ≫ f.left)
    (x : 𝟙_ _ ⟶ X) : specializePoint hX' hY' (x ≫ g) = specializePoint hX hY x ≫ s := by
  obtain ⟨z, rfl⟩ := (genericSectionEquiv hX).surjective x
  rw [genericSectionEquiv_apply, ← pullSection_natural hX hX' gen, specializePoint_pullSection,
    specializePoint_pullSection, pullSection_natural hY hY' red]

variable [IsAlgClosed T] {n : ℕ}

/-- The kernel of reduction has no torsion of unit order. -/
theorem specializePoint_eq_zero_of_nsmul (hn : IsUnit (n : V)) {x : 𝟙_ _ ⟶ X}
    (hx : n • x = 0) (hred : specializePoint hX hY x = 0) : x = 0 := by
  obtain ⟨d, hd⟩ := exists_relativeDimension_valuation A
  let z := (genericSectionEquiv hX).symm x
  have hz : n • z = 0 := by rw [← map_nsmul, hx, map_zero]
  have hzero : hY.pullSection z = 0 := hred
  have vanish : toUnit (Over.mk (specMap (residue V))) ≫ z = 0 := by
    rw [← AddMonObj.comp_zero (toUnit (Over.mk (specMap (residue V))))]
    apply Over.OverMorphism.ext
    change specMap (residue V) ≫ z.left = specMap (residue V) ≫ (0 : 𝟙_ _ ⟶ A).left
    rw [← hY.pullSection_comp, ← hY.pullSection_comp, hzero, map_zero]
  exact (genericSectionEquiv hX).symm.map_eq_zero_iff.mp
    (Variety.eq_zero_of_nsmul_eq_zero_of_comp_eq_zero hd hn hz vanish)

/-- Hensel lift through the étale multiplication map, keeping the image equal
 to the zero section. In particular no cardinality estimate is needed. -/
theorem exists_torsionSection_of_special (hn : IsUnit (n : V))
    (y : 𝟙_ _ ⟶ Y) (hy : n • y = 0) :
    ∃ z : 𝟙_ _ ⟶ A, n • z = 0 ∧ hY.pullSection z = y := by
  obtain ⟨d, hd⟩ := exists_relativeDimension_valuation A
  let f := n • 𝟙 A
  have : Etale f.left := (Variety.finiteEtale_nsmul_of_unit hd hn).2
  let : HenselianLocalRing V := henselian_valuationSubring V
  let t := hY.pointEquiv y
  have ht : t ≫ f = 0 := by
    rw [show f = n • 𝟙 A from rfl, AddMonObj.comp_nsmul, Category.comp_id,
      ← map_nsmul, hy, map_zero]
  let e : 𝟙_ _ ⟶ A := 0
  have sq : t.left ≫ f.left = specMap (residue V) ≫ e.left := by
    simpa [e, Hom.zero_def] using congrArg CommaMorphism.left ht
  obtain ⟨u, hu⟩ := WeakNeron.LocalPoints.reducePoint_residue_surjective f.left V e.left ⟨t.left, sq⟩
  have base : u.val ≫ A.hom = 𝟙 _ := by
    rw [← f.w, ← Category.assoc, u.property]
    exact e.w
  let z : 𝟙_ _ ⟶ A := Over.homMk u.val base
  have kill : z ≫ f = 0 := Over.OverMorphism.ext u.property
  refine ⟨z, by simpa only [f, AddMonObj.comp_nsmul, Category.comp_id] using kill,
    hY.pointEquiv.injective (Over.OverMorphism.ext ?_)⟩
  change (hY.pullSection z).left ≫ ρ.left = t.left
  rw [hY.pullSection_comp]
  exact congrArg Subtype.val hu

/-- The order-linear specialization equivalence at a unit level. -/
def specializeTorsionEquiv (hn : IsUnit (n : V)) :
    Submodule.torsionBy O (𝟙_ _ ⟶ X) (n : O) ≃ₗ[O]
      Submodule.torsionBy O (𝟙_ _ ⟶ Y) (n : O) := by
  refine LinearEquiv.ofBijective ((specializePoint hX hY).restrict (fun x hx ↦ ?_)) ?_
  · rw [Submodule.mem_torsionBy_iff] at hx ⊢
    rw [← map_smul, hx, map_zero]
  refine ⟨?_, fun y ↦ ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    apply Subtype.ext
    apply specializePoint_eq_zero_of_nsmul hX hY hn _ (congrArg Subtype.val hx)
    rw [← Nat.cast_smul_eq_nsmul O]
    exact x.property
  · have hy : n • y.val = 0 := by rw [← Nat.cast_smul_eq_nsmul O]; exact y.property
    obtain ⟨z, hz, he⟩ := exists_torsionSection_of_special hY hn y.val hy
    refine ⟨⟨hX.pullSection z, ?_⟩, Subtype.ext ((specializePoint_pullSection hX hY z).trans he)⟩
    rw [Submodule.mem_torsionBy_iff, Nat.cast_smul_eq_nsmul, ← map_nsmul, hz, map_zero]

theorem specializeTorsionEquiv_apply (hn : IsUnit (n : V))
    (x : Submodule.torsionBy O (𝟙_ _ ⟶ X) (n : O)) :
    (specializeTorsionEquiv hX hY hn x).val = specializePoint hX hY x.val := rfl

/-- Both marked test-point equations come from one and only one integral section. -/
theorem specializeTorsionEquiv_section (hn : IsUnit (n : V))
    (x : Submodule.torsionBy O (𝟙_ _ ⟶ X) (n : O)) :
    ∃! z : 𝟙_ _ ⟶ A, n • z = 0 ∧ specMap V.subtype ≫ z.left = x.val.left ≫ π.left ∧
      specMap (residue V) ≫ z.left = (specializeTorsionEquiv hX hY hn x).val.left ≫ ρ.left := by
  let z := (genericSectionEquiv hX).symm x.val
  have hz : n • z = 0 := by
    rw [← Nat.cast_smul_eq_nsmul O, ← map_smul, (Submodule.mem_torsionBy_iff _ _).mp x.property,
      map_zero]
  refine ⟨z, ⟨hz, genericSectionEquiv_symm_comp hX x.val, (specializePoint_comp hX hY x.val).symm⟩,
    fun w hw ↦ ?_⟩
  apply (genericSectionEquiv hX).injective
  rw [LinearEquiv.apply_symm_apply, genericSectionEquiv_apply]
  apply hX.pointEquiv.injective
  apply Over.OverMorphism.ext
  change (hX.pullSection w).left ≫ π.left = x.val.left ≫ π.left
  rw [hX.pullSection_comp, hw.2.1]

omit [IsAlgClosed T] in
theorem isUnit_of_coprime_residueChar {p : ℕ} [CharP (ResidueField V) p]
    (hn : n.Coprime p) : IsUnit (n : V) := by
  rw [← residue_ne_zero_iff_isUnit, map_natCast, Ne, CharP.cast_eq_zero_iff _ p]
  exact fun h ↦ CharP.char_ne_one (ResidueField V) p (hn.symm.eq_one_of_dvd h)

include hX hY in
/-- A rank-one marking at a prime-to-characteristic level specializes without
any hypothesis on dimension, polarization, or the residue field. -/
theorem specialRankOneOfGeneric {p : ℕ} [CharP (ResidueField V) p] (hn : n.Coprime p)
    (free : Nonempty ((O ⧸ Ideal.span {(n : O)}) ≃ₗ[O]
      Submodule.torsionBy O (𝟙_ _ ⟶ X) (n : O))) :
    Nonempty ((O ⧸ Ideal.span {(n : O)}) ≃ₗ[O] Submodule.torsionBy O (𝟙_ _ ⟶ Y) (n : O)) :=
  free.map fun e ↦ e.trans (specializeTorsionEquiv hX hY (isUnit_of_coprime_residueChar hn))

#print axioms genericSectionEquiv
#print axioms specializePoint_natural
#print axioms specializeTorsionEquiv
#print axioms specializeTorsionEquiv_section
#print axioms specialRankOneOfGeneric

end TorsionFields.Geometry.CMModel
