import Research.Geometry.CMEffective
import Lib.Shimura.AbelianScheme.GlobalCMScalarIsogeny
import Lib.Shimura.WeakNeron.ProperTorsion.Arcs.RationalHom

/-! Descent along prime-to-characteristic multiplication on an abelian variety. -/

noncomputable section
namespace TorsionFields.Geometry.CMModel

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits New New.Variety New.PointFn
open scoped MonoidalCategory

variable {k : Type} [Field k] {X Y T : Over (Spec (.of k))} {ι : Type}

private theorem smooth_pullback (π : Y ⟶ X) [Etale π.left] (r : T ⟶ X) [Smooth T.hom] :
    Smooth (pullback π r).hom := by
  have : Etale (pullback.snd π r).left := MorphismProperty.of_isPullback
    ((IsPullback.of_hasPullback π r).map (Over.forget _)) ‹Etale π.left›
  rw [← Over.w (pullback.snd π r)]
  infer_instance

-- Apply fpqc descent of products of sections with the second line trivial.
private theorem descendSection (M : LineBundle X.left ι) (π : Y ⟶ X)
    [Flat π.left] [Surjective π.left] [QuasiCompact π.left] (s : (M.pull π.left).H0 k)
    (constant : ∀ i (R : CommRingCat) (y z : Spec R ⟶ Y.left), y ≫ π.left = z ≫ π.left →
      LandsIn (y ≫ π.left) (M.opens i) → s.val i R y = s.val i R z) :
    ∃ v : M.H0 k, ∀ i (R : CommRingCat) (y : Spec R ⟶ Y.left),
      v.val i R (y ≫ π.left) = s.val i R y := by
  let O := (LineBundle.one : LineBundle X.left Unit)
  have hu : ((M.mul O.inv).pull π.left).IsSection (fun a ↦ s.val a.1) := by
    refine ⟨fun a ↦ (s.property.1.1 a.1).mono ?_, ?_⟩
    · simp [O]
    · intro a b R y ha hb
      simpa [O] using s.property.1.2 a.1 b.1 R y (by simpa [O] using ha) (by simpa [O] using hb)
  have hone : O.IsSection 1 := by simp [O, LineBundle.IsSection, IsRegularOn]
  obtain ⟨v, hv, hzero, heq⟩ := LineBundle.exists_isSection_eq_mul π.left hu hone
    (fun a R y z h hi ↦ constant a.1 R y z h (landsIn_inf.mp hi).1)
  refine ⟨⟨v, hv, hzero⟩, fun i R y ↦ ?_⟩
  by_cases hi : LandsIn (y ≫ π.left) (M.opens i)
  · simpa using heq i () R y hi landsIn_top
  · exact (hzero i R _ hi).trans (s.property.2 i R y hi).symm

variable [IsAlgClosed k]

-- A nonzero difference would be a unit on an open containing a k-point.
private theorem pointFn_ext_of_points (X : Over (Spec (.of k))) [Smooth X.hom]
    {U : X.left.Opens} {f g : PointFn X.left} (hf : f.IsRegularOn U) (hg : g.IsRegularOn U)
    (agree : ∀ x : 𝟙_ _ ⟶ X, LandsIn x.left U → f _ x.left = g _ x.left)
    (R : CommRingCat) (t : Spec R ⟶ X.left) (ht : LandsIn t U) : f R t = g R t := by
  have : IsReduced X.left := GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian X.hom
  obtain ⟨s, hs⟩ := hf.exists_ofSection
  obtain ⟨u, hu⟩ := hg.exists_ofSection
  suffices h : s - u = 0 by rw [← hs R t ht, ← hu R t ht, sub_eq_zero.mp h]
  by_contra h
  have hne : (X.left.basicOpen (s - u) : Set X.left).Nonempty := by
    simpa [Set.nonempty_iff_ne_empty] using h
  obtain ⟨x, hx⟩ := exists_point_mem X (X.left.basicOpen (s - u)).isOpen.isLocallyClosed hne
  have hx' : LandsIn x.left (X.left.basicOpen (s - u)) := by
    intro a _
    rw [Subsingleton.elim (α := Spec (.of k)) a default]
    exact hx
  have hU := hx'.mono (X.left.basicOpen_le _)
  exact ((landsIn_basicOpen hU _).mp hx').ne_zero
    (by simp [hs _ _ hU, hu _ _ hU, agree x hU])

/-- The kernel pair of an étale cover of smooth varieties is smooth. Thus agreement
on its `k`-points suffices for fpqc descent, including the formula at all ring-valued points. -/
theorem exists_section_of_etale (M : LineBundle X.left ι) (π : Y ⟶ X)
    [Smooth Y.hom] [Etale π.left] [Surjective π.left] [QuasiCompact π.left]
    (s : (M.pull π.left).H0 k)
    (constant : ∀ i (y z : 𝟙_ _ ⟶ Y), y ≫ π = z ≫ π → LandsIn (y ≫ π).left (M.opens i) →
      s.val i _ y.left = s.val i _ z.left) :
    ∃ v : M.H0 k, ∀ i (R : CommRingCat) (y : Spec R ⟶ Y.left),
      v.val i R (y ≫ π.left) = s.val i R y := by
  let Z := pullback π π
  let p := pullback.fst π π
  let q := pullback.snd π π
  have : Smooth Z.hom := smooth_pullback π π
  have eq : p ≫ π = q ≫ π := pullback.condition
  apply descendSection M π s
  intro i R y z hyz hi
  let T := Over.mk (y ≫ Y.hom)
  let a : T ⟶ Y := Over.homMk y
  let b : T ⟶ Y := Over.homMk z (by
    change z ≫ Y.hom = y ≫ Y.hom
    rw [← Over.w π, ← Category.assoc, ← Category.assoc, hyz])
  let t : T ⟶ Z := pullback.lift a b (Over.OverMorphism.ext hyz)
  have hp : t ≫ p = a := pullback.lift_fst ..
  have hq : t ≫ q = b := pullback.lift_snd ..
  let U := p.left ⁻¹ᵁ (M.pull π.left).opens i ⊓ q.left ⁻¹ᵁ (M.pull π.left).opens i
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
  simpa only [PointFn.pull, ← Over.comp_left, hp, hq, a, b, Over.homMk_left] using
    pointFn_ext_of_points Z reg₁ reg₂ agree R t.left ht

variable {A B : Over (Spec (.of k))} [IsAbelianScheme A] [IsAbelianScheme B] {n : ℕ}

/-- Multiplication by `n` prime to the characteristic is a finite étale isogeny. -/
theorem finiteEtale_nsmul (A : Over (Spec (.of k))) [IsAbelianScheme A] (hn : (n : k) ≠ 0) :
    IsIsogeny (n • 𝟙 A) ∧ Etale (n • 𝟙 A).left := by
  have hn' : n ≠ 0 := fun h ↦ hn (by rw [h, Nat.cast_zero])
  have := isFinite_nsmul_id A hn'
  have : IsAdditive (n • 𝟙 A) := isAdditive_of_universal (by simp [comp_nsmul, smul_add])
  have hπ := isIsogeny_of_locallyQuasiFinite (n • 𝟙 A) inferInstance
    (IsAbelianScheme.nsmul_surjective n hn')
  exact ⟨hπ, etale_of_comp_eq_nsmul _ (𝟙 A) hn (Category.comp_id _)⟩

/-- Fibrewise constant sections of `[n]`-pullbacks descend, with their full evaluation formula. -/
theorem exists_section_of_nsmul (M : LineBundle A.left ι) (hn : (n : k) ≠ 0)
    (s : (M.pull (n • 𝟙 A).left).H0 k)
    (constant : ∀ i (y z : 𝟙_ _ ⟶ A), y ≫ (n • 𝟙 A) = z ≫ (n • 𝟙 A) →
      LandsIn (y ≫ (n • 𝟙 A)).left (M.opens i) → s.val i _ y.left = s.val i _ z.left) :
    ∃ v : M.H0 k, ∀ i (R : CommRingCat) (y : Spec R ⟶ A.left),
      v.val i R (y ≫ (n • 𝟙 A).left) = s.val i R y := by
  obtain ⟨_, _⟩ := finiteEtale_nsmul A hn
  exact exists_section_of_etale M (n • 𝟙 A) s constant

/-- For `n` invertible, killing the `k`-valued `n`-torsion suffices for divisibility by `[n]`.
The scheme kernel is étale, so its points detect equality with the zero morphism. -/
theorem exists_additive_factor_of_nsmul (hn : (n : k) ≠ 0) (h : A ⟶ B) [IsAdditive h]
    (kill : ∀ x : 𝟙_ _ ⟶ A, n • x = 0 → x ≫ h = 0) :
    ∃ g : A ⟶ B, IsAdditive g ∧ (n • 𝟙 A) ≫ g = h := by
  let π := n • 𝟙 A
  obtain ⟨hπ, he⟩ := finiteEtale_nsmul A hn
  let z : 𝟙_ _ ⟶ A := 0
  let K := pullback π z
  let j := pullback.fst π z
  have : Smooth (𝟙_ (Over (Spec (.of k)))).hom := inferInstanceAs (Smooth (𝟙 (Spec (.of k))))
  have : Smooth K.hom := smooth_pullback π z
  have hj : j ≫ π = 0 := pullback.condition.trans (AddMonObj.comp_zero _)
  have hjh : j ≫ h = 0 := by
    apply WeakNeron.ProperTorsion.GenericHom.hom_ext_points
    intro x
    rw [← Category.assoc, AddMonObj.comp_zero]
    apply kill
    have e : (x ≫ j) ≫ π = 0 := by rw [Category.assoc, hj, AddMonObj.comp_zero]
    simpa only [π, comp_nsmul, Category.comp_id] using e
  have kill' {T : Over (Spec (.of k))} (x : T ⟶ A) (hx : x ≫ π = 0) : x ≫ h = 0 := by
    let t : T ⟶ K := pullback.lift x (CartesianMonoidalCategory.toUnit T)
      (hx.trans (AddMonObj.comp_zero _).symm)
    have ht : t ≫ j = x := pullback.lift_fst ..
    rw [← ht, Category.assoc, hjh, AddMonObj.comp_zero]
  have : IsLinear (R := ℤ) π := ⟨fun a ↦ by simp [AddGrpObj.zsmul_comp]⟩
  have : IsLinear (R := ℤ) h := ⟨fun a ↦ by simp [AddGrpObj.zsmul_comp]⟩
  obtain ⟨g, ⟨hg, eq⟩, _⟩ := existsUnique_linear_factor_of_isogeny (O := ℤ) π h kill'
  exact ⟨g, hg.toIsAddMonHom, eq⟩

end TorsionFields.Geometry.CMModel
