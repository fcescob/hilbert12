import Research.Geometry.BranchNormalized
import Research.Geometry.UniformEtale

/-! Simultaneous étaleness above a single open, for all return ideals of a
proper model. The open is on the normalized generic subvariety; the maps,
their finite degrees and the ramification bound come from the given model. -/
noncomputable section
namespace TorsionFields.Geometry.Model
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField VerticalBranch CoprimeLifting
open scoped Classical

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  (Y : Model K) {x : Y.geometricFiber L} {a b : Id K}

abbrev normalReturn (h : Y.geometricEnd L a x = x) : Y.normalComponent x ⟶ Y.normalComponent x :=
  normalLift (onClosure (Y.geometricEnd L a) h)

abbrev normalBase (x : Y.geometricFiber L) :=
  Y.normalProjection x ≫ pullback.snd Y.π (genericMap K L)

instance normalBase_proper [IsProper Y.π] (x : Y.geometricFiber L) : IsProper (Y.normalBase x) := by
  have := Y.normalProjection_finite x
  unfold normalBase
  infer_instance

lemma normalReturn_finite [IsProper Y.π] (h : Y.geometricEnd L a x = x) : IsFinite (Y.normalReturn h) := by
  have := Y.normalMap_finite x
  have := Y.isFinite_geometricEnd L a
  exact normalLift_finite _

omit [NumberField L] in
lemma normalReturn_projection (h : Y.geometricEnd L a x = x) :
    Y.normalReturn h ≫ Y.normalProjection x = Y.normalProjection x ≫ Y.geometricEnd L a := by
  rw [normalReturn,normalProjection,normalLift_normalMap_assoc,onClosure_ι,Category.assoc]

omit [NumberField L] in
lemma normalReturn_over (h : Y.geometricEnd L a x = x) :
    Y.normalReturn h ≫ Y.normalBase x = Y.normalBase x := by
  rw [normalBase,← Category.assoc,Y.normalReturn_projection,Category.assoc]
  exact congrArg (Y.normalProjection x ≫ ·) (Y.baseEnd_snd _ _)

omit [NumberField L] in
lemma geometricEnd_mul (a b : Id K) : Y.geometricEnd L (a*b) = Y.geometricEnd L a ≫ Y.geometricEnd L b :=
  Y.baseEnd_mul _ _ _

omit [NumberField L] in
lemma geometricEnd_pow (a : Id K) (m : ℕ) :
    Y.geometricEnd L (a^m) = End.of (Y.geometricEnd L a)^m := by
  induction m with
  | zero => rw [pow_zero,geometricEnd,Y.baseEnd_one,pow_zero,End.one_def]
  | succ m ih => rw [pow_succ',Y.geometricEnd_mul,ih,pow_succ,End.mul_def]

lemma normalReturn_mul (ha : Y.geometricEnd L a x = x) (hb : Y.geometricEnd L b x = x)
    (hab : Y.geometricEnd L (a*b) x = x) :
    Y.normalReturn hab = Y.normalReturn ha ≫ Y.normalReturn hb := by
  apply Y.poweredMap_ext
  rw [Y.normalReturn_projection,Category.assoc (Y.normalReturn ha),Y.normalReturn_projection,
    ← Category.assoc (Y.normalReturn ha),Y.normalReturn_projection,
    Category.assoc (Y.normalProjection x) (Y.geometricEnd L a),Y.geometricEnd_mul]

omit [NumberField L] in
lemma geometricEnd_pow_fixed (ha : Y.geometricEnd L a x = x) (m : ℕ) :
    Y.geometricEnd L (a^m) x = x := by
  induction m with
  | zero => rw [pow_zero,geometricEnd,Y.baseEnd_one]; rfl
  | succ m ih => rw [pow_succ,Y.geometricEnd_mul,Scheme.Hom.comp_apply,ih,ha]

lemma normalReturn_pow (ha : Y.geometricEnd L a x = x) (m : ℕ)
    (hm : Y.geometricEnd L (a^m) x = x) :
    Y.normalReturn hm = End.of (Y.normalReturn ha)^m := by
  induction m with
  | zero =>
    apply Y.poweredMap_ext
    rw [Y.normalReturn_projection,pow_zero,pow_zero,End.one_def,Category.id_comp,
      geometricEnd,Y.baseEnd_one,Category.comp_id]
  | succ m ih =>
    have h := Y.geometricEnd_pow_fixed ha m
    have hb : Y.geometricEnd L (a*a^m) x = x := by rw [← pow_succ']; exact hm
    have he : Y.normalReturn hm = Y.normalReturn hb := by
      apply Y.poweredMap_ext
      rw [Y.normalReturn_projection,Y.normalReturn_projection,pow_succ']
    rw [he,Y.normalReturn_mul ha h,ih h,pow_succ,End.mul_def]

variable [IsProper Y.π]

lemma branch_normalReturn_le (ha : Y.geometricEnd L a x = x) {m : ℕ} (hm : 0 < m)
    (hm' : Y.geometricEnd L (a^m) x = x) :
    branch (Y.normalReturn ha) ⊆ branch (Y.normalReturn hm') := by
  have := LocallyOfFiniteType.isLocallyNoetherian (Y.normalBase x)
  have := Y.normalReturn_finite ha
  rw [Y.normalReturn_pow ha m hm']
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [pow_succ',End.mul_def,branch_comp (normalVariety_integrallyClosed _)]
  exact Set.subset_union_left

/-- The order of quantifiers is essential: choose the open before choosing
any of the infinitely many return operators or their iterates. -/
theorem uniform_etale_returns {m : ℕ} (hm : 0 < m)
    (fix : ∀ a : Id K, Y.geometricEnd L (a^m) x = x)
    (V : (Y.normalComponent x).Opens) [Nonempty V] :
    ∃ W : (Y.normalComponent x).Opens, W ≤ V ∧ Dense (W : Set (Y.normalComponent x)) ∧
      IsAffineOpen W ∧ ∀ (a : Id K) (ha : Y.geometricEnd L a x = x), Etale (Y.normalReturn ha ∣_ W) := by
  have h := Y.finite_powered_branch fix hm
  obtain ⟨W,hW,hd,hA,_,he⟩ := exists_uniform_etale_open_le (Y.normalBase x)
    (normalVariety_integrallyClosed _) h (by
      intro y hy
      obtain ⟨a,ha⟩ := Set.mem_iUnion.mp hy
      exact ha.1) V
  refine ⟨W,hW,hd,hA,fun a ha => ?_⟩
  have := Y.normalReturn_finite ha
  exact he _ ((Y.branch_normalReturn_le ha hm (fix a)).trans
    (Set.subset_iUnion (fun b => branch (Y.poweredMap fix b)) a))

#print axioms normalReturn_pow
#print axioms uniform_etale_returns
end TorsionFields.Geometry.Model
