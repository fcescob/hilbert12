import Research.Geometry.TangentMatrixAlgebra
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! The relative tangent representation of the return ideals at a field point.
The representation, its comparison with dual numbers, and its base change
are independent of any choice of affine neighborhood or coordinates. -/
noncomputable section
namespace TorsionFields.Geometry
open AlgebraicGeometry CategoryTheory IsLocalRing TrivSqZeroExt TensorProduct
open ReturnComparison Disk TangentMatrix
open scoped TorsionFields.Geometry.Dual Classical

namespace TangentMatrix
variable {R D E : Type} [CommRing R] [Field D] [Field E] {X : Scheme.{0}}
  (π : X ⟶ Spec (CommRingCat.of R)) (y : X) (p : X.presheaf.stalk y →+* D)

/-- Read derivations on a pair of affine charts through the given point. -/
def affineEquiv {U : (Spec (CommRingCat.of R)).Opens} (hU : IsAffineOpen U)
    {V : X.Opens} (hV : IsAffineOpen V) (hy : y ∈ V) (e : V ≤ π ⁻¹ᵁ U) :
    Space (stalkBase π y) p ≃ₗ[D]
      Space (π.appLE U V e).hom (p.comp (X.presheaf.germ V y hy).hom) := by
  let x : V := ⟨y, hy⟩
  letI := TopCat.Presheaf.algebra_section_stalk X.presheaf x
  haveI := hV.isLocalization_stalk x
  let b := (Spec.preimage hU.fromSpec).hom
  have hb : sp b = hU.fromSpec := Spec.map_preimage _
  refine chartEquiv (S := ↥(X.presheaf.stalk x)) (hV.primeIdealOf x).asIdeal.primeCompl b
    (π.appLE U V e).hom (stalkBase π y) p ?_ ?_
  · intro f g h
    apply sp_inj
    rw [← cancel_mono hU.fromSpec, ← hb, ← sp_comp, ← sp_comp, h]
  · apply sp_inj
    rw [sp_comp, sp_comp, hb, sp_stalkBase]
    change Spec.map (X.presheaf.germ V y hy) ≫ Spec.map (π.appLE U V e) ≫ hU.fromSpec = _
    rw [IsAffineOpen.SpecMap_appLE_fromSpec π hU hV e, ← Category.assoc]
    exact congrArg (· ≫ π) (hV.fromSpecStalk_eq_fromSpecStalk hy)

variable [LocallyOfFiniteType π]

lemma finite_stalk : FiniteDimensional D (Space (stalkBase π y) p) := by
  obtain ⟨_, ⟨V, hV, rfl⟩, hy, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ y) isOpen_univ
  have h : V ≤ π ⁻¹ᵁ ⊤ := fun _ _ => trivial
  let F := affineEquiv π y p (isAffineOpen_top _) hV hy h
  have := finite (π.finiteType_appLE (isAffineOpen_top _) hV h).essFiniteType
    (p.comp (X.presheaf.germ V y hy).hom)
  exact Module.Finite.equiv F.symm

lemma finrank_stalk_change (E : Type) [Field E] [Algebra D E] :
    Module.finrank E (Space (stalkBase π y) ((algebraMap D E).comp p)) =
      Module.finrank D (Space (stalkBase π y) p) := by
  obtain ⟨_, ⟨V, hV, rfl⟩, hy, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ y) isOpen_univ
  have h : V ≤ π ⁻¹ᵁ ⊤ := fun _ _ => trivial
  let F := affineEquiv π y p (isAffineOpen_top _) hV hy h
  let G := affineEquiv π y ((algebraMap D E).comp p) (isAffineOpen_top _) hV hy h
  have hr := finrank_change E (π.finiteType_appLE (isAffineOpen_top _) hV h).essFiniteType
    (p.comp (X.presheaf.germ V y hy).hom)
  exact G.finrank_eq.trans (hr.trans F.finrank_eq.symm)

end TangentMatrix

variable {K D E : Type} [Field K] [NumberField K] [Field D] [Algebra K D] [Field E]

namespace Model
variable (Y : Model K) (P : Y.Pt D)

/-- The stalk is taken at the image of the point, which need not have residue field `D`. -/
abbrev tangentPoint : Y.X := P.val (closedPoint D)

abbrev tangentEval : Y.X.presheaf.stalk (Y.tangentPoint P) →+* D :=
  sectionEval P.val (Y.tangentPoint P) rfl

/-- Derivations over the integral base, valued in the field of definition. -/
abbrev TangentSpace : Type :=
  ↥(Space (stalkBase Y.π (Y.tangentPoint P)) (Y.tangentEval P))

instance tangentSpace_finite : FiniteDimensional D (Y.TangentSpace P) :=
  finite_stalk Y.π _ _

/-- It suffices that a single smooth chart of dimension `n` contains the point. -/
theorem finrank_tangentSpace_of_chart {n : ℕ} {U : (Base K).Opens} (hU : IsAffineOpen U)
    {V : Y.X.Opens} (hV : IsAffineOpen V) (hy : Y.tangentPoint P ∈ V) (e : V ≤ Y.π ⁻¹ᵁ U)
    (h : RingHom.IsStandardSmoothOfRelativeDimension n (Y.π.appLE U V e).hom) :
    Module.finrank D (Y.TangentSpace P) = n :=
  (affineEquiv Y.π _ (Y.tangentEval P) hU hV hy e).finrank_eq.trans (finrank_smooth h _)

theorem finrank_tangentSpace (n : ℕ) [SmoothOfRelativeDimension n Y.π] :
    Module.finrank D (Y.TangentSpace P) = n := by
  obtain ⟨_, hU, _, hV, hy, e, h⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension
      (n := n) (f := Y.π) (Y.tangentPoint P)
  exact Y.finrank_tangentSpace_of_chart P hU hV hy e h

lemma sp_tangentEval : sp (Y.tangentEval P) ≫ Y.X.fromSpecStalk (Y.tangentPoint P) = P.val :=
  sp_sectionEval rfl

/-- Realize a derivation on the original scheme. -/
def tangentVector (v : Y.TangentSpace P) : Y.Vector P where
  map := sp (dualHom v) ≫ Y.X.fromSpecStalk (Y.tangentPoint P)
  atPoint := by
    rw [← Category.assoc, ← sp_comp]
    exact Y.sp_tangentEval P
  «over» := by
    rw [Category.assoc, ← sp_stalkBase, ← sp_comp, dualHom_base, sp_comp, sp_comp,
      sp_stalkBase, ← Category.assoc (sp (Y.tangentEval P)), Y.sp_tangentEval, P.property]

lemma tangentVector_map_injective : Function.Injective (fun v => (Y.tangentVector P v).map) := by
  intro v w h
  exact dualHom_injective (sp_inj ((cancel_mono (Y.X.fromSpecStalk (Y.tangentPoint P))).mp h))

lemma Vector.map_injective : Function.Injective (Vector.map (Y := Y) (P := P)) := by
  rintro ⟨f, _, _⟩ ⟨g, _, _⟩ (h : f = g)
  subst g
  rfl

lemma tangentVector_surjective : Function.Surjective (Y.tangentVector P) := by
  intro V
  have hy : V.map (closedPoint (DualNumber D)) = Y.tangentPoint P := by
    have he := congrArg (fun f : Spec (CommRingCat.of D) ⟶ Y.X => f (closedPoint D)) V.atPoint
    change V.map (sp (Dual.reduce D) _) = _ at he
    rwa [show sp (Dual.reduce D) (closedPoint D) = closedPoint (DualNumber D) from
      comap_closedPoint (Dual.reduce D)] at he
  let g := sectionEval V.map (Y.tangentPoint P) hy
  have hg : sp g ≫ Y.X.fromSpecStalk (Y.tangentPoint P) = V.map := sp_sectionEval hy
  have hp : (Dual.reduce D).comp g = Y.tangentEval P := by
    apply sp_inj
    rw [← cancel_mono (Y.X.fromSpecStalk (Y.tangentPoint P)), sp_comp, Category.assoc,
      hg, V.atPoint, Y.sp_tangentEval]
  have hb : g.comp (stalkBase Y.π (Y.tangentPoint P)) =
      (Dual.base D).comp ((Y.tangentEval P).comp (stalkBase Y.π (Y.tangentPoint P))) := by
    apply sp_inj
    rw [sp_comp, sp_comp, sp_comp, sp_stalkBase, ← Category.assoc, hg, V.over,
      ← Category.assoc (sp (Y.tangentEval P)), Y.sp_tangentEval, P.property]
  refine ⟨ofDual g hp hb, Vector.map_injective Y P ?_⟩
  change sp (dualHom (ofDual g hp hb)) ≫ _ = _
  rw [dualHom_ofDual, hg]

/-- The linear tangent space parametrizes all geometric tangent vectors. -/
def tangentEquiv : Y.TangentSpace P ≃ Y.Vector P :=
  Equiv.ofBijective (Y.tangentVector P)
    ⟨fun _ _ h => Y.tangentVector_map_injective P (congrArg Vector.map h),
      Y.tangentVector_surjective P⟩

lemma tangentVector_zero : (Y.tangentVector P 0).map = sp (Dual.base D) ≫ P.val := by
  change sp ((Dual.base D).comp (Y.tangentEval P)) ≫ _ = _
  rw [sp_comp, Category.assoc, Y.sp_tangentEval]

lemma tangentVector_nonzero_iff (v : Y.TangentSpace P) :
    (Y.tangentVector P v).Nonzero ↔ v ≠ 0 := by
  rw [Vector.Nonzero, ← Y.tangentVector_zero]
  exact not_congr (Y.tangentVector_map_injective P).eq_iff

lemma tangentVector_smul (v : Y.TangentSpace P) (c : D) :
    (Y.tangentVector P (c • v)).map =
      sp (Dual.change (RingHom.id D) c) ≫ (Y.tangentVector P v).map := by
  simp only [tangentVector, dualHom_smul, sp_comp, Category.assoc]

/-- The actual stabilizer, not just a chosen submonoid of good returns. -/
def returnSubmonoid : Submonoid (Id K) where
  carrier := {a | Y.act a P = P}
  one_mem' := Y.act_one P
  mul_mem' {a b} ha hb := (Y.act_mul a b P).trans ((congrArg (Y.act b) ha).trans hb)

@[simp] lemma mem_returnSubmonoid (a : Id K) : a ∈ Y.returnSubmonoid P ↔ Y.act a P = P := Iff.rfl

lemma return_map (a : Y.returnSubmonoid P) : P.val ≫ Y.ψ a.val = P.val :=
  congrArg Subtype.val (show Y.act a.val P = P from a.property)

lemma return_point (a : Y.returnSubmonoid P) :
    Y.ψ a.val (Y.tangentPoint P) = Y.tangentPoint P :=
  congrArg (fun f : Spec (CommRingCat.of D) ⟶ Y.X => f (closedPoint D)) (Y.return_map P a)

/-- Pullback on germs followed by precomposition of derivations. -/
def tangentMap (a : Y.returnSubmonoid P) : Module.End D (Y.TangentSpace P) :=
  precomp (loop (Y.ψ a.val) (Y.tangentPoint P) (Y.return_point P a))
    (RingHom.ext (loop_stalkBase (Y.over a.val) (Y.return_point P a)))
    (sectionEval_loop (Y.return_map P a) rfl (Y.return_point P a))

lemma tangentVector_map (a : Y.returnSubmonoid P) (v : Y.TangentSpace P) :
    (Y.tangentVector P (Y.tangentMap P a v)).map = (Y.tangentVector P v).map ≫ Y.ψ a.val := by
  simp only [tangentVector, tangentMap, dualHom_precomp, sp_comp, Category.assoc,
    loop_fromSpecStalk]

/-- The two reversals (pullback on germs and precomposition) give the
geometric action. Commutativity puts it in the usual `End` convention. -/
def tangentAction : Y.returnSubmonoid P →* Module.End D (Y.TangentSpace P) where
  toFun := Y.tangentMap P
  map_one' := by
    apply LinearMap.ext
    intro v
    apply Y.tangentVector_map_injective P
    change (Y.tangentVector P (Y.tangentMap P 1 v)).map = (Y.tangentVector P v).map
    rw [tangentVector_map, Submonoid.coe_one, Y.one, Category.comp_id]
  map_mul' a b := by
    apply LinearMap.ext
    intro v
    apply Y.tangentVector_map_injective P
    change (Y.tangentVector P (Y.tangentMap P (a*b) v)).map =
      (Y.tangentVector P (Y.tangentMap P a (Y.tangentMap P b v))).map
    rw [tangentVector_map, tangentVector_map, tangentVector_map, Submonoid.coe_mul,
      mul_comm a.val b.val, Y.mul, Category.assoc]

lemma tangentVector_action (a : Y.returnSubmonoid P) (v : Y.TangentSpace P) :
    (Y.tangentVector P (Y.tangentAction P a v)).map = (Y.tangentVector P v).map ≫ Y.ψ a.val :=
  Y.tangentVector_map P a v

lemma tangentVector_eigen_iff (v : Y.TangentSpace P) (χ : IdealCharacter K D)
    (h : χ.domain ≤ Y.returnSubmonoid P) : (Y.tangentVector P v).Eigen χ ↔
      ∀ a (ha : a ∈ χ.domain), Y.tangentAction P ⟨a, h ha⟩ v = (χ.value a).val • v := by
  constructor
  · intro he a ha
    apply Y.tangentVector_map_injective P
    dsimp only
    rw [tangentVector_action, tangentVector_smul]
    exact he a ha
  · intro he a ha
    rw [← Y.tangentVector_action P ⟨a, h ha⟩ v, he a ha, tangentVector_smul]

theorem vector_of_eigen {χ : IdealCharacter K D} (h : χ.domain ≤ Y.returnSubmonoid P)
    {v : Y.TangentSpace P} (hv : v ≠ 0)
    (he : ∀ a (ha : a ∈ χ.domain), Y.tangentAction P ⟨a, h ha⟩ v = (χ.value a).val • v) :
    (Y.tangentVector P v).Nonzero ∧ (Y.tangentVector P v).Eigen χ :=
  ⟨(Y.tangentVector_nonzero_iff P v).mpr hv, (Y.tangentVector_eigen_iff P v χ h).mpr he⟩

end Model

#print axioms Model.tangentSpace_finite
#print axioms Model.finrank_tangentSpace
#print axioms Model.tangentEquiv
#print axioms Model.tangentAction
#print axioms Model.vector_of_eigen
end TorsionFields.Geometry
