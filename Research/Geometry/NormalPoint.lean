import Research.Geometry.UniformReturns
import Research.Geometry.CoprimeLifting
import Research.TowerLifting

/-! Complex points of the normalization of a closed subvariety of the generic
fiber over the number field. The power stabilizing the subvariety is fixed
before the action on the normalization is formed. -/
noncomputable section
namespace TorsionFields.Geometry.Model
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField VerticalBranch
open CoprimeLifting PlaceLocal TorsionFields.Rigidity.TowerLifting

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] (Y : Model K)
  {x : Y.geometricFiber K} {m : ℕ}

/-- The normalized scheme is defined over `K`, not over `ℂ`. -/
abbrev NormalPoint (x : Y.geometricFiber K) :=
  {p : Sp ℂ ⟶ Y.normalComponent x // p ≫ Y.normalBase x = sp (algebraMap K ℂ)}

/-- Forget the branch of the normalization. -/
def normalPush (p : Y.NormalPoint x) : Y.Pt ℂ :=
  ⟨p.val ≫ Y.normalProjection x ≫ pullback.fst Y.π (genericMap K K), by
    rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc (Y.normalProjection x),
      ← Category.assoc, show p.val ≫ Y.normalProjection x ≫ pullback.snd Y.π (genericMap K K) =
        sp (algebraMap K ℂ) from p.property, genericMap, genericMap, sp, ← Spec.map_comp]
    rfl⟩

@[simp] lemma genericPoint_normalPush (p : Y.NormalPoint x) :
    Y.genericPoint (Y.normalPush p) = p.val ≫ Y.normalProjection x := by
  apply pullback.hom_ext
  · rw [Y.genericPoint_fst, Category.assoc]; rfl
  · rw [Y.genericPoint_snd, Category.assoc]; exact p.property.symm

/-- Lift the given complex-valued point, not just its underlying prime. -/
private lemma lift_complex {X Z : Scheme.{0}} (f : X ⟶ Z) [LocallyOfFiniteType f]
    (P : Sp ℂ ⟶ Z) (h : P (IsLocalRing.closedPoint ℂ) ∈ Set.range f) :
    ∃ Q : Sp ℂ ⟶ X, Q ≫ f = P := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨z, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := P) x
    (IsLocalRing.closedPoint ℂ) hx
  let g := pullback.snd f P
  have : JacobsonSpace (pullback f P : Scheme) := LocallyOfFiniteType.jacobsonSpace g
  obtain ⟨w, -, hw⟩ := nonempty_inter_closedPoints (Z := Set.univ)
    ⟨z, Set.mem_univ _⟩ isClosed_univ.isLocallyClosed
  change IsClosed {w} at hw
  refine ⟨pointOfClosedPoint g w hw ≫ pullback.fst f P, ?_⟩
  rw [Category.assoc, pullback.condition, ← Category.assoc, pointOfClosedPoint_comp, Category.id_comp]

omit [Algebra K ℂ] in
lemma range_normalProjection (x : Y.geometricFiber K) :
    Set.range (Y.normalProjection x) = closure {x} := by
  rw [← range_pointClosureι]
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨p, rfl⟩
    exact ⟨normalMap _ p, rfl⟩
  · rintro _ ⟨p, rfl⟩
    obtain ⟨q, rfl⟩ := (normalMap (pointClosure x)).surjective p
    exact ⟨q, rfl⟩

/-- Existence of a branch above a point whose support lies on the chosen
subvariety. The support is taken in the generic fiber over `K`. -/
theorem exists_normalPoint (P : Y.Pt ℂ)
    (hP : Y.genericPoint P (IsLocalRing.closedPoint ℂ) ∈ closure {x}) :
    ∃ p : Y.NormalPoint x, Y.normalPush p = P := by
  have := Y.normalProjection_finite x
  rw [← Y.range_normalProjection x] at hP
  obtain ⟨p, hp⟩ := lift_complex (Y.normalProjection x) (Y.genericPoint P) hP
  have hb : p ≫ Y.normalBase x = sp (algebraMap K ℂ) := by
    rw [normalBase, ← Category.assoc, hp, Y.genericPoint_snd]
  refine ⟨⟨p, hb⟩, Y.genericPoint_injective ?_⟩
  rw [Y.genericPoint_normalPush]
  exact hp

lemma range_normalPush (x : Y.geometricFiber K) :
    Set.range (Y.normalPush (x := x)) =
      {P : Y.Pt ℂ | Y.genericPoint P (IsLocalRing.closedPoint ℂ) ∈ closure {x}} := by
  refine Set.Subset.antisymm ?_ fun P hP => Y.exists_normalPoint P hP
  rintro _ ⟨p, rfl⟩
  rw [Set.mem_ofPred, Y.genericPoint_normalPush, ← Y.range_normalProjection]
  exact Set.mem_range_self _

lemma finite_normalPush_fiber (x : Y.geometricFiber K) (P : Y.Pt ℂ) :
    (Y.normalPush (x := x) ⁻¹' {P}).Finite := by
  have := Y.normalProjection_finite x
  have := finite_point_fiber (Y.normalProjection x) (Y.genericPoint P)
  apply Set.finite_coe_iff.mp
  refine Finite.of_injective (fun p => (⟨p.val.val, ?_⟩ :
    {q : Sp ℂ ⟶ Y.normalComponent x // q ≫ Y.normalProjection x = Y.genericPoint P})) ?_
  · exact (Y.genericPoint_normalPush p.val).symm.trans
      (congrArg Y.genericPoint (show Y.normalPush p.val = P from p.property))
  · intro p q h
    have e := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext e)

variable (fix : ∀ a : Id K, Y.geometricEnd K (a^m) x = x)

omit [Algebra K ℂ] in
lemma poweredMap_over (a : Id K) : Y.poweredMap fix a ≫ Y.normalBase x = Y.normalBase x :=
  Y.normalReturn_over (fix a)

/-- Action on the branches by the actual maps of the normalization. -/
def normalAct (a : Id K) (p : Y.NormalPoint x) : Y.NormalPoint x :=
  ⟨p.val ≫ Y.poweredMap fix a, by rw [Category.assoc, Y.poweredMap_over, p.property]⟩

@[simp] lemma normalAct_one (p : Y.NormalPoint x) : Y.normalAct fix 1 p = p := by
  apply Subtype.ext
  simp [normalAct, Y.poweredMap_one]

lemma normalAct_mul (a b : Id K) (p : Y.NormalPoint x) :
    Y.normalAct fix (a * b) p = Y.normalAct fix b (Y.normalAct fix a p) := by
  apply Subtype.ext
  simp only [normalAct, mul_comm a b, Y.poweredMap_mul, Category.assoc]

lemma normalAct_commute (a b : Id K) : Function.Commute (Y.normalAct fix a) (Y.normalAct fix b) := by
  intro p
  rw [← Y.normalAct_mul, ← Y.normalAct_mul, mul_comm]

def normalAction : Id K →* Function.End (Y.NormalPoint x) where
  toFun := Y.normalAct fix
  map_one' := funext (Y.normalAct_one fix)
  map_mul' a b := funext fun p => by
    change Y.normalAct fix (a*b) p = Y.normalAct fix a (Y.normalAct fix b p)
    rw [mul_comm, Y.normalAct_mul]

lemma normalAct_pow (a : Id K) (n : ℕ) :
    Y.normalAct fix (a^n) = (Y.normalAct fix a)^[n] := by
  induction n with
  | zero => exact funext fun p => by rw [pow_zero, Y.normalAct_one]; rfl
  | succ n ih =>
    funext p
    rw [pow_succ, Y.normalAct_mul, ih, Function.iterate_succ_apply']

@[simp] lemma normalPush_normalAct (a : Id K) (p : Y.NormalPoint x) :
    Y.normalPush (Y.normalAct fix a p) = Y.act (a^m) (Y.normalPush p) := by
  apply Subtype.ext
  change (p.val ≫ Y.poweredMap fix a) ≫ Y.normalProjection x ≫ pullback.fst Y.π (genericMap K K) =
    (p.val ≫ Y.normalProjection x ≫ pullback.fst Y.π (genericMap K K)) ≫ Y.ψ (a^m)
  rw [Category.assoc, ← Category.assoc (Y.poweredMap fix a), Y.poweredMap_projection,
    Category.assoc (Y.normalProjection x), geometricEnd, Y.baseEnd_fst]
  simp only [normalProjection, Category.assoc]

variable [IsProper Y.π]

theorem normalAct_surjective (a : Id K) : Function.Surjective (Y.normalAct fix a) := by
  intro p
  let f := Y.poweredMap fix a
  have := surjective_of_isDominant_of_isClosed_range f f.isClosedMap.isClosed_range
  obtain ⟨q, hq⟩ := lift_complex f p.val (f.surjective _)
  refine ⟨⟨q, ?_⟩, Subtype.ext hq⟩
  rw [← Y.poweredMap_over fix a, ← Category.assoc, show q ≫ Y.poweredMap fix a = p.val from hq,
    p.property]

lemma finite_normalAct_fiber (a : Id K) (p : Y.NormalPoint x) :
    (Y.normalAct fix a ⁻¹' {p}).Finite := by
  have := finite_point_fiber (Y.poweredMap fix a) p.val
  apply Set.finite_coe_iff.mp
  refine Finite.of_injective (fun q => (⟨q.val.val, congrArg Subtype.val
    (show Y.normalAct fix a q.val = p from q.property)⟩ :
    {r : Sp ℂ ⟶ Y.normalComponent x // r ≫ Y.poweredMap fix a = p.val})) ?_
  intro q r h
  have e := congrArg Subtype.val h
  exact Subtype.ext (Subtype.ext e)

variable (a b : Id K) (cop : (degree (Y.poweredMap fix a)).Coprime (degree (Y.poweredMap fix b)))
include cop

/-- The coprime square lifts in the specified complex fiber over `K`. -/
theorem normalAct_coprimeLift : CoprimeLift (Y.normalAct fix a) (Y.normalAct fix b) := by
  intro u v e
  have comm : Y.poweredMap fix b ≫ Y.poweredMap fix a = Y.poweredMap fix a ≫ Y.poweredMap fix b := by
    rw [← Y.poweredMap_mul, ← Y.poweredMap_mul, mul_comm]
  obtain ⟨w, hw, hw'⟩ := CoprimeLifting.square (Y.normalBase x) (normalVariety_integrallyClosed _)
    _ _ _ _ comm cop u.val v.val (congrArg Subtype.val e)
  refine ⟨⟨w, ?_⟩, Subtype.ext hw, Subtype.ext hw'⟩
  rw [← Y.poweredMap_over fix b, ← Category.assoc, hw, u.property]

theorem normalAct_bijOn_level {p : Y.NormalPoint x} {r : ℕ} (hp : Y.normalAct fix (b^r) p = p)
    (n : ℕ) : Set.BijOn (Y.normalAct fix (b^r)) (Y.normalAct fix (a^n) ⁻¹' {p})
      (Y.normalAct fix (a^n) ⁻¹' {p}) := by
  rw [Y.normalAct_pow] at hp
  rw [Y.normalAct_pow, Y.normalAct_pow]
  exact (Y.normalAct_coprimeLift fix a b cop).bijOn_level (Y.normalAct_commute fix a b)
    (Y.finite_normalAct_fiber fix a) hp n

theorem normalAct_tree_subset_periodicPts {p : Y.NormalPoint x}
    (hp : p ∈ Function.periodicPts (Y.normalAct fix b)) :
    Tree (Y.normalAct fix a) p ⊆ Function.periodicPts (Y.normalAct fix b) :=
  (Y.normalAct_coprimeLift fix a b cop).tree_subset_periodicPts (Y.normalAct_commute fix a b)
    (Y.finite_normalAct_fiber fix a) hp

/-- The return permutes the entire tree even when its levels are not nested. -/
theorem normalAct_bijOn_tree {p : Y.NormalPoint x} {r : ℕ} (hp : Y.normalAct fix (b^r) p = p) :
    Set.BijOn (Y.normalAct fix (b^r)) (Tree (Y.normalAct fix a) p) (Tree (Y.normalAct fix a) p) := by
  have hl : CoprimeLift (Y.normalAct fix a) (Y.normalAct fix (b^r)) := by
    rw [Y.normalAct_pow]
    exact (Y.normalAct_coprimeLift fix a b cop).iterate_right r
  have hc := Y.normalAct_commute fix a (b^r)
  have he := hl.image_tree hc p
  rw [hp] at he
  refine ⟨Set.mapsTo_iff_image_subset.mpr he.le, ?_, he.ge⟩
  apply (Function.bijOn_periodicPts _).injOn.mono
  exact hl.tree_subset_periodicPts hc (Y.finite_normalAct_fiber fix a)
    (Function.mk_mem_periodicPts Nat.one_pos hp)

#print axioms exists_normalPoint
#print axioms finite_normalPush_fiber
#print axioms normalPush_normalAct
#print axioms normalAct_surjective
#print axioms finite_normalAct_fiber
#print axioms normalAct_coprimeLift
#print axioms normalAct_bijOn_level
#print axioms normalAct_tree_subset_periodicPts
#print axioms normalAct_bijOn_tree
end TorsionFields.Geometry.Model
