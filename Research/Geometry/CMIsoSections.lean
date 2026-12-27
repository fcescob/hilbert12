import Lib.Shimura.ArcExtension
import Lib.Shimura.AbelianScheme.CMRationalDivisionPoints
import Lib.Shimura.CongruenceRelation.KernelReduction

/-
Adapted from AxiomMath/erh-totally-real, New/Derivatives/Vacuum/IsogenyThetaSection.lean.
Only the general complex isogeny and section descent arguments are used here.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits New New.Variety New.PointFn
open scoped Classical MonoidalCategory

namespace ERH.VacuumDescent

variable {Y X : Over (Spec (CommRingCat.of ℂ))} {ι : Type} (L : LineBundle X.left ι)

/-- A regular section of the pulled-back line with equal readings on the fibres
of an fpqc cover descends, with its exact readings on every affine test point. -/
private theorem descendSection {R : Type} [CommRing R] {Y X : Over (Spec (.of R))}
    (L : LineBundle X.left ι) (π : Y ⟶ X) [Flat π.left] [Surjective π.left] [QuasiCompact π.left]
    (s : (L.pull π.left).H0 R)
    (constant : ∀ i (B : CommRingCat) (y z : Spec B ⟶ Y.left), y ≫ π.left = z ≫ π.left →
      LandsIn (y ≫ π.left) (L.opens i) → s.val i B y = s.val i B z) :
    ∃ v : L.H0 R, ∀ i (B : CommRingCat) (y : Spec B ⟶ Y.left), v.val i B (y ≫ π.left) = s.val i B y := by
  let O := (LineBundle.one : LineBundle X.left Unit)
  have hu : ((L.mul O.inv).pull π.left).IsSection (fun a ↦ s.val a.1) := by
    refine ⟨fun a ↦ (s.property.1.1 a.1).mono ?_, ?_⟩
    · simp [O]
    · intro a b B y ha hb
      simpa [O] using s.property.1.2 a.1 b.1 B y (by simpa [O] using ha) (by simpa [O] using hb)
  have hone : O.IsSection 1 := by simp [O, LineBundle.IsSection, IsRegularOn]
  obtain ⟨r, hr, hzero, heq⟩ := LineBundle.exists_isSection_eq_mul π.left hu hone
    (fun a B y z h hi ↦ constant a.1 B y z h (landsIn_inf.mp hi).1)
  refine ⟨⟨r, hr, hzero⟩, fun i B y ↦ ?_⟩
  by_cases hi : LandsIn (y ≫ π.left) (L.opens i)
  · simpa using heq i () B y hi landsIn_top
  · exact (hzero i B _ hi).trans (s.property.2 i B y hi).symm

/-- All complex points separate a reduced scheme locally of finite type over ℂ. -/
private theorem separatingComplexPoints (Z : Over (Spec (CommRingCat.of ℂ))) [IsReduced Z.left]
    [LocallyOfFiniteType Z.hom] :
    IsSeparatingFamily (fun x : 𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ Z ↦ x.left) := by
  refine ⟨inferInstance, dense_iff_inter_open.mpr fun U hU hn ↦ ?_⟩
  obtain ⟨x, hx⟩ := exists_point_mem Z hU.isLocallyClosed hn
  exact ⟨_, hx, x, congrArg x.left (Subsingleton.elim (α := Spec (CommRingCat.of ℂ)) _ _)⟩

/-- On a proper complex scheme, finiteness of the fibres on complex points
detects quasi-finiteness. Each such fibre is a finite union of closed points,
and any failure of quasi-finiteness would meet a complex point. -/
private theorem quasiFiniteOfComplexFibres (π : Y ⟶ X) [IsProper π.left] [LocallyOfFiniteType X.hom]
    [LocallyOfFiniteType Y.hom]
    (finite : ∀ x : ComplexPoint Y, Finite {y : ComplexPoint Y // y ≫ π = x ≫ π}) :
    LocallyQuasiFinite π.left := by
  let c := IsLocalRing.closedPoint ℂ
  have closed {A : Over (Spec (CommRingCat.of ℂ))} [LocallyOfFiniteType A.hom] (x : ComplexPoint A) :
      IsClosed ({x.left c} : Set A.left) :=
    ((pointEquivClosedPoint A.hom) ⟨x.left, Over.w x⟩).property
  apply π.left.quasiFiniteLocus_eq_top_iff.mp
  apply top_le_iff.mp
  intro y _
  by_contra hy
  obtain ⟨x, hx⟩ := exists_point_mem Y π.left.quasiFiniteLocus.isOpen.isClosed_compl.isLocallyClosed
    (show ((π.left.quasiFiniteLocus : Set Y.left)ᶜ).Nonempty from ⟨y, hy⟩)
  have hxc : x.left c ∉ π.left.quasiFiniteLocus := by
    change x.left (default : Spec (CommRingCat.of ℂ)) ∉ π.left.quasiFiniteLocus at hx
    simpa only [Subsingleton.elim c (default : Spec (CommRingCat.of ℂ))] using hx
  apply hxc
  let F := {z : ComplexPoint Y // z ≫ π = x ≫ π}
  let points : F → Y.left := fun a ↦ a.val.left c
  have hclosed : IsClosed (Set.range points) := by
    rw [Set.range_eq_iUnion]
    exact isClosed_iUnion_of_finite fun a ↦ closed a.val
  let W : Set Y.left := π.left ⁻¹' {(x ≫ π).left c}
  have hw : IsClosed W := (closed (x ≫ π)).preimage π.left.continuous
  have sub : W ⊆ Set.range points := by
    intro y hy
    by_contra hn
    obtain ⟨z, hz⟩ := exists_point_mem Y (hw.isLocallyClosed.inter hclosed.isOpen_compl.isLocallyClosed)
      (show (W ∩ (Set.range points)ᶜ).Nonempty from ⟨y, hy, hn⟩)
    have hz' : z.left c ∈ W ∩ (Set.range points)ᶜ := by
      simpa only [Subsingleton.elim c (default : Spec (CommRingCat.of ℂ))] using hz
    have eq : z ≫ π = x ≫ π := Over.OverMorphism.ext
      (ext_of_apply_closedPoint_eq X.hom (Over.w _) (Over.w _) hz'.1)
    exact hz'.2 ⟨⟨z, eq⟩, rfl⟩
  have hfin : (π.left ⁻¹' {π.left (x.left c)}).Finite := (Set.finite_range points).subset sub
  have : Finite (π.left.fiber (π.left (x.left c))) := (π.left.fiberHomeo _).finite_iff.mpr hfin.to_subtype
  exact Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber.mpr (isOpen_discrete _)

/-- The scheme kernel of a complex isogeny has reduced coordinate ring. -/
private theorem exists_reduced_kernel [AddObj Y] [AddObj X] (π : Y ⟶ X) [IsIsogeny π]
    [IsSeparated X.hom] : ∃ (S : CommAlgCat ℂ) (j : specOver ℂ S ⟶ Y),
      IsFiniteKernelRing π S j ∧ _root_.IsReduced S := by
  obtain ⟨S, j, finite, flat, closed, zero, ker⟩ := exists_finite_kernel_ring (f := π) inferInstance
  refine ⟨S, j, ⟨finite, flat, closed, zero, ker⟩, ⟨fun {a} hn ↦ ?_⟩⟩
  by_contra ha
  obtain ⟨o, ho⟩ := cartier ℂ (Over.mono_of_mono_left j) (fun x y z ↦
    ker _ (by simp [add_comp, AddGrpObj.sub_comp, zero])) ha
  exact ho (isNilpotent_iff_eq_zero.mp (hn.map o))

/-- On a uniformised complex abelian variety every nonzero multiplication
map is an isogeny. The lattice count proves finiteness without an embedding
or a choice of theta coordinates. -/
theorem isIsogeny_multiple_of_uniformisation {A : Over (Spec (CommRingCat.of ℂ))} [IsAbelianScheme A]
    {V : Type} [FinComplexSpace V] (u : Uniformisation A V) {m : ℕ} (hm : m ≠ 0) :
    IsIsogeny (m • 𝟙 A) := by
  let π := m • 𝟙 A
  let K := {y : ComplexPoint A // m • y = 0}
  have : Finite K := Nat.finite_of_card_ne_zero ((u.card_torsion hm).trans_ne (pow_ne_zero _ hm))
  have : IsProper π.left := by
    have : IsProper (π.left ≫ A.hom) := by rw [Over.w]; infer_instance
    exact IsProper.of_comp π.left A.hom
  have : IsAdditive π := isAdditive_of_universal (by simp [π, comp_nsmul])
  refine isIsogeny_of_locallyQuasiFinite π (quasiFiniteOfComplexFibres π fun x ↦ ?_)
    (IsAbelianScheme.nsmul_surjective m hm)
  let d (a : {y : ComplexPoint A // y ≫ π = x ≫ π}) : K :=
    ⟨a.val - x, by simpa [π, comp_nsmul, nsmul_sub] using sub_eq_zero.mpr a.property⟩
  exact Finite.of_injective d (fun a b h ↦ Subtype.ext (sub_left_inj.mp (congrArg Subtype.val h)))

open CartesianMonoidalCategory in
/-- A section of the pullback of a line along a complex isogeny descends as
soon as its readings agree on complex points in each fibre. Cartier's theorem
makes the finite kernel reduced, so testing at complex points also controls
the readings at points over nonreduced algebras. -/
theorem exists_section_of_isogeny (π : Y ⟶ X) [AddObj Y] [AddObj X] [IsIsogeny π]
    [Smooth Y.hom] [IsSeparated X.hom] (s : (L.pull π.left).H0 ℂ)
    (constant : ∀ i (y z : 𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ Y), y ≫ π = z ≫ π →
      LandsIn (y ≫ π).left (L.opens i) → s.val i _ y.left = s.val i _ z.left) :
    ∃ v : L.H0 ℂ, ∀ i (B : CommRingCat) (y : Spec B ⟶ Y.left), v.val i B (y ≫ π.left) = s.val i B y := by
  obtain ⟨S, j, ⟨hfinite, _, _, hzero, hker⟩, red⟩ := exists_reduced_kernel π
  let H := specOver ℂ S
  let Z := Y ⊗ H
  let p : Z ⟶ Y := fst Y H
  let q : Z ⟶ Y := p + snd Y H ≫ j
  have eq : p ≫ π = q ≫ π := by simp [q, add_comp, hzero]
  have : IsReduced H.left := inferInstanceAs (IsReduced (Spec (.of S)))
  have : Smooth (snd Y H).left := inferInstanceAs (Smooth (pullback.snd Y.hom H.hom))
  have : IsFinite H.hom := (IsFinite.SpecMap_iff _).2 (RingHom.finite_algebraMap.mpr hfinite)
  have : IsLocallyNoetherian H.left := LocallyOfFiniteType.isLocallyNoetherian H.hom
  have : LocallyOfFiniteType Z.hom := by
    rw [← Over.w (snd Y H)]
    infer_instance
  have : IsReduced Z.left := GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian (snd Y H).left
  have sep := separatingComplexPoints Z
  apply descendSection L π s
  intro i B y z hyz hi
  let T := Over.mk (y ≫ Y.hom)
  let a : T ⟶ Y := Over.homMk y
  let b : T ⟶ Y := Over.homMk z (by
    change z ≫ Y.hom = y ≫ Y.hom
    rw [← Over.w π, ← Category.assoc, ← Category.assoc, hyz])
  have hab : a ≫ π = b ≫ π := Over.OverMorphism.ext hyz
  obtain ⟨d, hd⟩ := hker (b - a) (by simp [AddGrpObj.sub_comp, hab])
  let t : T ⟶ Z := lift a d
  have hp : t ≫ p = a := lift_fst _ _
  have hq : t ≫ q = b := by simp [q, comp_add, hp, t, hd]
  let U := p.left ⁻¹ᵁ (L.pull π.left).opens i ⊓ q.left ⁻¹ᵁ (L.pull π.left).opens i
  have reg₁ : ((s.val i).pull p.left).IsRegularOn U := ((s.property.1.1 i).pull _).mono inf_le_left
  have reg₂ : ((s.val i).pull q.left).IsRegularOn U := ((s.property.1.1 i).pull _).mono inf_le_right
  have agree (w : 𝟙_ _ ⟶ Z) (hw : LandsIn w.left U) :
      (s.val i).pull p.left _ w.left = (s.val i).pull q.left _ w.left :=
    constant i (w ≫ p) (w ≫ q) (by simp [eq]) (landsIn_preimage.mp (landsIn_inf.mp hw).1)
  have ht : LandsIn t.left U := by
    refine landsIn_inf.mpr ⟨landsIn_preimage.mpr ?_, landsIn_preimage.mpr ?_⟩
    · rw [← Over.comp_left, hp]
      exact hi
    · rw [← Over.comp_left, hq]
      exact landsIn_preimage.mpr (hyz ▸ hi)
  simpa only [PointFn.pull, ← Over.comp_left, hp, hq, a, b, Over.homMk_left] using sep.pointFn_ext reg₁ reg₂ agree B t.left ht

end ERH.VacuumDescent
