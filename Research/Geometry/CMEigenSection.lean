import Research.Geometry.CMEffective
import Lib.General.Geometry.EffectiveProjectiveTwist
import Lib.General.LinearAlgebra.Eigenvalues

/-! Symmetrising a translation eigensection before descent along multiplication. -/
noncomputable section
namespace TorsionFields.Geometry.CMModel
open AlgebraicGeometry CategoryTheory New
open scoped MonoidalCategory

variable {k : Type} [Field k] {A : Over (Spec (.of k))} {ι κ : Type}

/-- Pullback on chart readings, before imposing the section and support conditions. -/
private def pullReadings (ι : Type) (p : A ⟶ A) : Module.End k (ι → PointFn A.left) where
  toFun s i := (s i).pull p.left
  map_add' _ _ := rfl
  map_smul' a s := by
    funext i B t
    change (Spec.preimage ((t ≫ p.left) ≫ A.hom)).hom a * s i B (t ≫ p.left) =
      (Spec.preimage (t ≫ A.hom)).hom a * s i B (t ≫ p.left)
    rw [Category.assoc, Over.w]

private lemma pullReadings_mem {L : LineBundle A.left ι} {s : ι → PointFn A.left}
    (hs : s ∈ L.H0 k) (p : A ⟶ A) : pullReadings ι p s ∈ (L.pull p.left).H0 k :=
  ⟨hs.1.pull p.left, fun i B t ht ↦ hs.2 i B (t ≫ p.left) ht⟩

private lemma mulReadings_mem {L : LineBundle A.left ι} {N : LineBundle A.left κ}
    {s : ι → PointFn A.left} {u : κ → PointFn A.left} (hs : s ∈ L.H0 k) (hu : u ∈ N.H0 k) :
    (fun a : ι × κ ↦ s a.1 * u a.2) ∈ (L.mul N).H0 k := by
  refine ⟨⟨fun a ↦ (hs.1.1 a.1).mul (hu.1.1 a.2), ?_⟩, ?_⟩
  · intro a b B t ha hb
    obtain ⟨ha₁, ha₂⟩ := landsIn_inf.mp ha
    obtain ⟨hb₁, hb₂⟩ := landsIn_inf.mp hb
    change s a.1 B t * u a.2 B t = _
    rw [hs.1.2 _ _ B t ha₁ hb₁, hu.1.2 _ _ B t ha₂ hb₂]
    exact mul_mul_mul_comm ..
  · intro a B t ha
    change s a.1 B t * u a.2 B t = 0
    by_cases h : LandsIn t (L.opens a.1)
    · rw [hu.2 _ B t (fun h' ↦ ha (landsIn_inf.mpr ⟨h, h'⟩)), mul_zero]
    · rw [hs.2 _ B t h, zero_mul]

private lemma exists_generic_ne [IsIntegral A.left] {L : LineBundle A.left ι}
    {s : ι → PointFn A.left} (hs : s ∈ L.H0 k) (hne : s ≠ 0) :
    ∃ i, s i _ (A.left.fromSpecStalk (genericPoint A.left)) ≠ 0 := by
  by_contra! h
  apply hne
  funext i B t
  by_cases ht : LandsIn t (L.opens i)
  · exact Variety.eq_of_agree_at_generic (hs.1.1 i) ((0 : L.H0 k).property.1.1 i)
      (fun _ ↦ h i) ht
  · exact hs.2 i B t ht

variable [IsAlgClosed k] [IsAbelianScheme A]

/-- The kernel acts on the pullback by commuting translations. A common eigenvector
transforms by the same scalar at every rational point, including off the given chart. -/
private lemma exists_translation_eigensection (M : LineBundle A.left ι) (f : A ⟶ A)
    [IsAdditive f] [Module.Finite k ((M.pull f.left).H0 k)]
    (hex : ∃ s : (M.pull f.left).H0 k, s ≠ 0) :
    ∃ s ∈ (M.pull f.left).H0 k, s ≠ 0 ∧
      ∀ d : 𝟙_ _ ⟶ A, d ≫ f = 0 → ∃ c : k, ∀ i (x : 𝟙_ _ ⟶ A),
        s i _ (x + d).left = c * s i _ x.left := by
  let K := {d : 𝟙_ _ ⟶ A // d ≫ f = 0}
  let T (d : K) := pullReadings ι (translation d.val)
  have stable (d : K) (s) (hs : s ∈ (M.pull f.left).H0 k) : T d s ∈ (M.pull f.left).H0 k := by
    have h : translation d.val ≫ f = f := by simp [translation, add_comp, d.property]
    have hp := pullReadings_mem hs (translation d.val)
    rw [← LineBundle.pull_comp, ← Over.comp_left, h] at hp
    exact hp
  have comm (a b : K) (s) (_ : s ∈ (M.pull f.left).H0 k) : T a (T b s) = T b (T a s) := by
    have h : translation a.val ≫ translation b.val = translation b.val ≫ translation a.val := by
      simp [translation, comp_add, add_assoc, add_comm, add_left_comm]
    funext i B t
    change s i B ((t ≫ (translation a.val).left) ≫ (translation b.val).left) =
      s i B ((t ≫ (translation b.val).left) ≫ (translation a.val).left)
    rw [Category.assoc, Category.assoc, ← Over.comp_left, h, Over.comp_left]
  obtain ⟨w, hw⟩ := hex
  let : Nontrivial ((M.pull f.left).H0 k) := ⟨w, 0, hw⟩
  obtain ⟨χ, -, s, hs, hne, hχ⟩ := exists_eigenvector_of_commute T stable comm bot_ne_top
  refine ⟨s, hs, hne, fun d hd ↦ ⟨χ ⟨d, hd⟩, fun i x ↦ ?_⟩⟩
  have he := congrFun (congrFun (congrFun (hχ ⟨d, hd⟩) i) _) x.left
  change s i _ (x.left ≫ (translation d).left) =
    (Spec.preimage (x.left ≫ A.hom)).hom (χ ⟨d, hd⟩) * s i _ x.left at he
  have hx : x ≫ translation d = x + d := by simp [translation, comp_add]
  rw [← Over.comp_left, hx, Over.w] at he
  change s i _ (x + d).left =
    (Spec.preimage (𝟙 (Spec (.of k)))).hom (χ ⟨d, hd⟩) * s i _ x.left at he
  rw [Spec.preimage_id] at he
  exact he

/-- Multiply an eigensection by its pullback under inversion. On a fibre, the
translation taking `y` to `z` also takes `-z` to `-y`, so both products have the
same scalar factor. No separability assumption is needed before descent. -/
theorem exists_fibre_constant_section_nsmul (M : LineBundle A.left ι) (n : ℕ)
    [Module.Finite k ((M.pull (n • 𝟙 A).left).H0 k)]
    (hex : ∃ s : (M.pull (n • 𝟙 A).left).H0 k, s ≠ 0) :
    ∃ v : ((M.mul (M.pull (-𝟙 A).left)).pull (n • 𝟙 A).left).H0 k, v ≠ 0 ∧
      ∀ i (y z : 𝟙_ _ ⟶ A), y ≫ (n • 𝟙 A) = z ≫ (n • 𝟙 A) →
        LandsIn (y ≫ (n • 𝟙 A)).left ((M.mul (M.pull (-𝟙 A).left)).opens i) →
        v.val i _ y.left = v.val i _ z.left := by
  let f := n • 𝟙 A
  have : IsAdditive f := isAdditive_of_universal (by simp [f, comp_nsmul])
  obtain ⟨s, hs, hne, eigen⟩ := exists_translation_eigensection M f hex
  let u := pullReadings ι (-𝟙 A) s
  have hu : u ∈ ((M.pull (-𝟙 A).left).pull f.left).H0 k := by
    have h : f ≫ (-𝟙 A) = (-𝟙 A) ≫ f := by simp [AddGrpObj.comp_neg, AddGrpObj.neg_comp]
    rw [← LineBundle.pull_comp, ← Over.comp_left, h, Over.comp_left, LineBundle.pull_comp]
    exact pullReadings_mem hs _
  have hune : u ≠ 0 := by
    intro h
    apply hne
    funext i B t
    have he := congrFun (congrFun (congrFun h i) B) (t ≫ (-𝟙 A).left)
    change s i B ((t ≫ (-𝟙 A).left) ≫ (-𝟙 A).left) = 0 at he
    change s i B t = 0
    simpa only [Category.assoc, ← Over.comp_left, AddGrpObj.comp_neg, Category.comp_id,
      neg_neg, Over.id_left] using he
  let v : ι × ι → PointFn A.left := fun a ↦ s a.1 * u a.2
  have hv : v ≠ 0 := by
    obtain ⟨i, hi⟩ := exists_generic_ne hs hne
    obtain ⟨j, hj⟩ := exists_generic_ne hu hune
    intro h
    exact mul_ne_zero hi hj (congrFun (congrFun (congrFun h (i, j)) _)
      (A.left.fromSpecStalk (genericPoint A.left)))
  have hmem : v ∈ ((M.mul (M.pull (-𝟙 A).left)).pull f.left).H0 k := by
    rw [show (M.mul (M.pull (-𝟙 A).left)).pull f.left =
      (M.pull f.left).mul ((M.pull (-𝟙 A).left).pull f.left) from rfl]
    exact mulReadings_mem hs hu
  refine ⟨⟨v, hmem⟩, fun h ↦ hv (congrArg Subtype.val h), ?_⟩
  · rintro ⟨i, j⟩ y z hyz _
    change y ≫ f = z ≫ f at hyz
    obtain ⟨c, hc⟩ := eigen (z - y) (by rw [AddGrpObj.sub_comp, hyz, sub_self])
    have h₁ := hc i y
    have h₂ := hc j (-z)
    rw [show y + (z - y) = z by abel] at h₁
    rw [show -z + (z - y) = -y by abel] at h₂
    change s i _ y.left * s j _ (y.left ≫ (-𝟙 A).left) =
      s i _ z.left * s j _ (z.left ≫ (-𝟙 A).left)
    simp only [← Over.comp_left, AddGrpObj.comp_neg, Category.comp_id, h₁, h₂]
    exact (mul_left_comm _ _ _).trans (mul_assoc _ _ _).symm

end TorsionFields.Geometry.CMModel
