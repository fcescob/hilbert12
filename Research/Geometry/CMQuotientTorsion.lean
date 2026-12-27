import Research.Geometry.CMFormula
import Research.Geometry.PointFiber

/-! Finite orbits on the quotient of a marked CM model. -/
noncomputable section
namespace TorsionFields.Geometry.CMModel.GoodModel
open AlgebraicGeometry CategoryTheory NumberField New CMReflex
open scoped Classical MonoidalCategory

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
  {L : IntermediateField K ℂ} [NumberField L]

section Points
variable {E : Type} [Field E] [CMType E] (G : GoodModel E L L.val.toRingHom)
  (Y : Model K) (q : G.A.left ⟶ Y.X)
  (hq : q ≫ Y.π = G.A.hom ≫ specMap (algebraMap (𝓞 K) (𝓞 L)))

/-- The complex point on the fixed marked fibre, projected to the quotient. -/
def quotientPoint (P : 𝟙_ _ ⟶ G.X) : Y.Pt ℂ := by
  refine ⟨P.left ≫ G.q.left ≫ q, ?_⟩
  rw [Category.assoc, Category.assoc, hq, ← Category.assoc G.q.left,
    G.cartesian.isPullback.w, Category.assoc, ← Category.assoc P.left, Over.w]
  change 𝟙 _ ≫ complexPoint L.val.toRingHom ≫ _ = _
  rw [Category.id_comp]
  apply ModelDescent.spMap_comp_eq
  exact RingHom.ext fun x ↦ (IsScalarTower.algebraMap_apply K L ℂ (x : K)).symm

lemma quotientPoint_val (P : 𝟙_ _ ⟶ G.X) :
    (G.quotientPoint Y q hq P).val = P.left ≫ G.q.left ≫ q := rfl

/-- Restricting to the marked fibre preserves finiteness of the fibres of `q`. -/
theorem finite_quotientPoint_fiber [IsFinite q] (R : Y.Pt ℂ) :
    (G.quotientPoint Y q hq ⁻¹' {R}).Finite := by
  have := finite_point_fiber q R.val
  apply Set.finite_coe_iff.mp
  refine Finite.of_injective (fun P : G.quotientPoint Y q hq ⁻¹' {R} ↦
    (⟨P.val.left ≫ G.q.left, ?_⟩ : {x : Spec (.of ℂ) ⟶ G.A.left // x ≫ q = R.val})) ?_
  · rw [Category.assoc]
    exact congrArg Subtype.val (show G.quotientPoint Y q hq P.val = R from P.property)
  · intro P Q e
    exact Subtype.ext (G.cartesian.pointEquiv.injective
      (Over.OverMorphism.ext (congrArg Subtype.val e)))

/-- Torsion stays at a fixed level. The marked points there are finite in number,
and every Galois translate is obtained through an embedding of a single number field. -/
theorem finiteOrbit_quotientPoint_of_torsion [IsGalois K L]
    (lifts : ∀ a : Id K, ∃ f γ x hx, Acts G γ x hx f ∧ f ≫ q = q ≫ Y.ψ a)
    {P : 𝟙_ _ ⟶ G.X} {n : ℕ} (hn : n ≠ 0) (hP : n • P = 0) :
    Y.FiniteOrbit (G.quotientPoint Y q hq P) := by
  let I := {x : 𝟙_ _ ⟶ G.X // n • x = 0}
  have : Finite I := Nat.finite_of_card_ne_zero ((G.u.card_torsion hn).trans_ne (pow_ne_zero _ hn))
  obtain ⟨D, _, _, factor⟩ := G.exists_marked_torsion_field K hn
  choose R hR using fun i : I ↦ factor i.val i.property
  unfold Model.FiniteOrbit
  refine Set.Finite.of_finite_image (f := Subtype.val) ?_ Subtype.val_injective.injOn
  refine (Set.finite_range (fun t : I × (D →ₐ[K] ℂ) ↦ specMap t.2.toRingHom ≫ R t.1 ≫ q)).subset ?_
  rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
  obtain ⟨f, γ, x, hx, act, cover⟩ := lifts a
  let i : I := ⟨residueAction hx hn hP, residueAction_killed hx hn hP⟩
  refine ⟨(i, γ.toAlgHom.comp D.val), ?_⟩
  have sp : specMap (γ.toAlgHom.comp D.val).toRingHom =
      specMap γ.toRingHom ≫ specMap D.val.toRingHom := (ModelDescent.spMap_comp_eq rfl).symm
  change specMap (γ.toAlgHom.comp D.val).toRingHom ≫ R i ≫ q = (P.left ≫ G.q.left ≫ q) ≫ Y.ψ a
  calc
    _ = (specMap γ.toRingHom ≫ i.val.left ≫ G.q.left) ≫ q := by
      rw [sp, ← hR i, Category.assoc, Category.assoc, Category.assoc]
    _ = (P.left ≫ G.q.left ≫ f) ≫ q := congrArg (· ≫ q) (act.2 n hn P hP).symm
    _ = _ := by simp only [Category.assoc, cover]

end Points

variable [IsGalois K L] {B : Row K} [CMType (field B)]
  (G : GoodModel (field B) L L.val.toRingHom) (Y : Model K) (q : G.A.left ⟶ Y.X)
  (hq : q ≫ Y.π = G.A.hom ≫ specMap (algebraMap (𝓞 K) (𝓞 L)))
  (fibers : ∀ x y : Spec (.of ℂ) ⟶ G.A.left, x ≫ q = y ≫ q ↔ ∃ f, UnitMap B G f ∧ x ≫ f = y)
  (lifts : ∀ a : Id K, ∃ f γ x hx, Acts G γ x hx f ∧ f ≫ q = q ≫ Y.ψ a)

include fibers lifts

/-- An equality of two ideal translates persists on all multiples of the lift.
Only relative linearity is used here, not a reciprocity law on nontorsion points. -/
theorem act_quotientPoint_eq_nsmul {a b : Id K} {P : 𝟙_ _ ⟶ G.X}
    (hab : Y.act a (G.quotientPoint Y q hq P) = Y.act b (G.quotientPoint Y q hq P)) (m : ℕ) :
    Y.act a (G.quotientPoint Y q hq (m • P)) = Y.act b (G.quotientPoint Y q hq (m • P)) := by
  obtain ⟨f, _, _, _, hf, hfa⟩ := lifts a
  obtain ⟨g, _, _, _, hg, hgb⟩ := lifts b
  have eq (Q : 𝟙_ _ ⟶ G.X) :
      Y.act a (G.quotientPoint Y q hq Q) = Y.act b (G.quotientPoint Y q hq Q) ↔
        ∃ u, UnitMap B G u ∧ (Q.left ≫ G.q.left ≫ f) ≫ u = Q.left ≫ G.q.left ≫ g := by
    rw [← fibers, Subtype.ext_iff]
    simp only [Model.act, quotientPoint_val, Category.assoc, hfa, hgb]
  obtain ⟨u, hu, he⟩ := (eq P).mp hab
  refine (eq _).mpr ⟨u, hu, ?_⟩
  obtain ⟨_, _, _, _, act⟩ := hu
  have move {s : Base L ⟶ Base L} {v : G.A.left ⟶ G.A.left}
      (hv : RelativeLinear (𝓞 (field B)) G.A G.A s v) :
      (m • P).left ≫ G.q.left ≫ v = (P.left ≫ G.q.left ≫ v) ≫ (m • 𝟙 G.A).left := by
    have hmul := G.complexPoint_mulMap (m : 𝓞 (field B)) P
    rw [G.mulMap_natCast, Nat.cast_smul_eq_nsmul] at hmul
    rw [← Category.assoc, ← hmul]
    simp only [Category.assoc, hv.nsmul_comp]
  rw [Category.assoc, Category.assoc] at he ⊢
  rw [move (hf.1.comp act.1), move hg.1, he]

/-- A fixed positive return time after a fixed tail leaves only finitely many
possible points below, and hence finitely many multiples upstairs. -/
theorem finiteOrbit_quotientPoint_iff [IsProper Y.π] [IsFinite q] (P : 𝟙_ _ ⟶ G.X) :
    Y.FiniteOrbit (G.quotientPoint Y q hq P) ↔ ∃ n : ℕ, n ≠ 0 ∧ n • P = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨_, hn, hP⟩ ↦ G.finiteOrbit_quotientPoint_of_torsion Y q hq lifts hn hP⟩
  let v := Classical.arbitrary (Place K)
  obtain ⟨i, j, hj, he⟩ := Y.finiteOrbit_tail h v
  rw [← Y.act_mul] at he
  let a := primeId v ^ i
  let S := {R : Y.Pt ℂ | Y.act (primeId v ^ j) R = R}
  have fin : (G.quotientPoint Y q hq ⁻¹' (Y.act a ⁻¹' S)).Finite :=
    ((Y.finite_return_points v hj).preimage' fun R _ ↦ Y.finite_act_fiber a R).preimage'
      fun R _ ↦ G.finite_quotientPoint_fiber Y q hq R
  have mem (m : ℕ) : m • P ∈ G.quotientPoint Y q hq ⁻¹' (Y.act a ⁻¹' S) := by
    change Y.act (primeId v ^ j) (Y.act a (G.quotientPoint Y q hq (m • P))) = _
    rw [← Y.act_mul]
    exact G.act_quotientPoint_eq_nsmul Y q hq fibers lifts he m
  obtain ⟨r, s, hrs, heq⟩ := fin.exists_lt_map_eq_of_forall_mem (f := fun m : ℕ ↦ m • P) mem
  exact ⟨s - r, (Nat.sub_pos_of_lt hrs).ne', by rw [sub_nsmul P hrs.le, heq, add_neg_cancel]⟩

end TorsionFields.Geometry.CMModel.GoodModel
