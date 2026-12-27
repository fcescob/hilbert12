import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.LinearDisjoint
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Localization.Finiteness

/-! Specialization of embeddings over a normal domain, and simultaneous extension
of embeddings of two fields of coprime degrees. -/
noncomputable section
namespace TorsionFields.Geometry.CoprimeLifting
open Polynomial
open scoped TensorProduct nonZeroDivisors

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  {Ω : Type*} [Field Ω] [Algebra R Ω]

/-- Extend a specialization, including when its kernel is nonzero. -/
lemma extend_specialization (A : Type*) [CommRing A] [Algebra R A]
    [FaithfulSMul R A] [Algebra.IsIntegral R A] [IsAlgClosed Ω] : Nonempty (A →ₐ[R] Ω) := by
  let p := RingHom.ker (algebraMap R Ω)
  have : p.IsPrime := RingHom.ker_isPrime _
  obtain ⟨⟨q, hq, hqp⟩⟩ := (inferInstance : Nonempty (p.primesOver A))
  let : Algebra (R ⧸ p) Ω := (algebraMap R Ω).kerLift.toAlgebra
  have : Module.IsTorsionFree (R ⧸ p) Ω :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (algebraMap R Ω).kerLift_injective
  have : Module.IsTorsionFree (R ⧸ p) (A ⧸ q) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (FaithfulSMul.algebraMap_injective _ _)
  let φ : (A ⧸ q) →ₐ[R ⧸ p] Ω := IsAlgClosed.lift
  refine ⟨⟨φ.toRingHom.comp (Ideal.Quotient.mk q), fun r => ?_⟩⟩
  exact φ.commutes (Ideal.Quotient.mk p r)

/-- If each element agrees with one member of a finite family of maps, a single
member works for all elements. For a finite list one separates the maps by a
linear combination with coefficients in the base. -/
private lemma simultaneous {ι : Type*} [Finite ι] (f : A →ₐ[R] Ω) (g : ι → A →ₐ[R] Ω)
    (hinf : (Set.range (algebraMap R Ω)).Infinite) (h : ∀ a, ∃ i, g i a = f a) :
    ∃ i, g i = f := by
  classical
  let := Fintype.ofFinite ι
  have sep (s : Finset ι) : ∃ a : A, ∀ i ∈ s, g i a = f a → g i = f := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert i s _ ih =>
      obtain ⟨a, ha⟩ := ih
      by_cases hi : g i = f
      · exact ⟨a, fun j hj e => (Finset.mem_insert.mp hj).elim (fun hji => hji ▸ hi)
          (fun hjs => ha j hjs e)⟩
      obtain ⟨b, hb⟩ := Function.ne_iff.mp (show (g i : A → Ω) ≠ f from
        fun e => hi (DFunLike.coe_injective e))
      obtain ⟨_, ⟨r, rfl⟩, hr⟩ := hinf.exists_notMem_finset
        (Finset.univ.image fun j => (f a - g j a) / (g j b - f b))
      refine ⟨a + algebraMap R A r * b, fun j hj e => ?_⟩
      rw [map_add, map_add, map_mul, map_mul, AlgHom.commutes, AlgHom.commutes] at e
      have he : algebraMap R Ω r * (g j b - f b) = f a - g j a := by
        rw [mul_sub, sub_eq_sub_iff_add_eq_add, add_comm _ (g j a), e, add_comm]
      have hjb : g j b = f b := by
        by_contra hn
        exact hr (Finset.mem_image.mpr ⟨j, Finset.mem_univ _,
          ((eq_div_iff (sub_ne_zero.mpr hn)).mpr he).symm⟩)
      rw [hjb] at e
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact (hb hjb).elim
      · exact ha j hj (add_right_cancel e)
  obtain ⟨a, ha⟩ := sep Finset.univ
  obtain ⟨i, hi⟩ := h a
  exact ⟨i, ha i (Finset.mem_univ _) hi⟩

variable {K E L F D : Type*} [Field K] [Field E] [Field L] [Field F] [Field D]
  [Algebra K E] [Algebra K L] [Algebra K F] [Algebra K D]

/-- No separability is needed: the tensor product itself is a field. -/
theorem tensor_isField (hc : (Module.finrank K E).Coprime (Module.finrank K L)) :
    IsField (E ⊗[K] L) := by
  apply IntermediateField.LinearDisjoint.isField_of_forall
  intro M _ _ i j
  apply IntermediateField.LinearDisjoint.of_finrank_coprime
  rw [(AlgEquiv.ofInjectiveField i).toLinearEquiv.finrank_eq,
    (AlgEquiv.ofInjectiveField j).toLinearEquiv.finrank_eq] at hc
  exact hc

/-- Independent choices of the two embeddings extend across the common field. -/
lemma combine [IsAlgClosed D] [Algebra.IsAlgebraic K F]
    (i : E →ₐ[K] F) (j : L →ₐ[K] F)
    (hc : (Module.finrank K E).Coprime (Module.finrank K L))
    (u : E →ₐ[K] D) (v : L →ₐ[K] D) :
    ∃ w : F →ₐ[K] D, (∀ a, w (i a) = u a) ∧ ∀ b, w (j b) = v b := by
  let T := E ⊗[K] L
  let p : T →ₐ[K] F := Algebra.TensorProduct.lift i j fun _ _ => Commute.all ..
  let q : T →ₐ[K] D := Algebra.TensorProduct.lift u v fun _ _ => Commute.all ..
  have hp (x : E) (y : L) : p (x ⊗ₜ[K] y) = i x * j y :=
    Algebra.TensorProduct.lift_tmul ..
  have hq (x : E) (y : L) : q (x ⊗ₜ[K] y) = u x * v y :=
    Algebra.TensorProduct.lift_tmul ..
  let : Field T := (tensor_isField hc).toField
  let : Algebra T F := p.toRingHom.toAlgebra
  let : Algebra T D := q.toRingHom.toAlgebra
  have : IsScalarTower K T F := .of_algebraMap_eq' p.comp_algebraMap.symm
  have : IsScalarTower K T D := .of_algebraMap_eq' q.comp_algebraMap.symm
  have : Algebra.IsAlgebraic T F := Algebra.IsAlgebraic.tower_top T (K := K)
  let w : F →ₐ[T] D := IsAlgClosed.lift
  have hw (t : T) : w (p t) = q t := w.commutes t
  refine ⟨w.restrictScalars K, fun a => ?_, fun b => ?_⟩
  · change w (i a) = u a
    simpa only [hp, hq, map_one, mul_one] using hw (a ⊗ₜ[K] (1 : L))
  · change w (j b) = v b
    simpa only [hp, hq, map_one, one_mul] using hw ((1 : E) ⊗ₜ[K] b)

variable [Algebra R K] [Algebra R E] [Algebra R D]
  [IsScalarTower R K E] [IsScalarTower R K D] [Algebra A E] [IsScalarTower R A E]
  [Module.Finite R A]

/-- Restrict an embedding of the generic field to integral elements. -/
def integralMap (i : E →ₐ[K] D) : A →ₐ[R] integralClosure R D :=
  let g := (i.restrictScalars R).comp (IsScalarTower.toAlgHom R A E)
  g.codRestrict _ fun x => (IsIntegral.of_finite R x).map g

variable [IsDomain R] [IsDomain A] [IsIntegrallyClosed R] [IsFractionRing R K]
  [IsAlgClosed D] [Module.Finite K E]

/-- A fixed specialization of the absolute integral closure realizes every
geometric point of a finite cover by varying the generic embedding. Normality
is used in comparing the two minimal polynomials. -/
lemma specializes (K E : Type*) [Field K] [Field E] [Algebra R K] [IsFractionRing R K]
    [Algebra K D] [IsScalarTower R K D] [Algebra K E] [Module.Finite K E]
    [Algebra R E] [Algebra A E] [IsScalarTower R K E] [IsScalarTower R A E]
    (ρ : integralClosure R D →ₐ[R] Ω) (u : A →ₐ[R] Ω)
    (hinf : (Set.range (algebraMap R Ω)).Infinite) :
    ∃ i : E →ₐ[K] D, ρ.comp (integralMap i) = u := by
  apply simultaneous u (fun i : E →ₐ[K] D => ρ.comp (integralMap i)) hinf
  intro a
  let p := minpoly R a
  have ha := IsIntegral.of_finite R a
  have hm : p.Monic := minpoly.monic ha
  have hs : (p.map (algebraMap R (integralClosure R D))).Splits := by
    apply Splits.of_splits_algebraMap (A := D) (IsAlgClosed.splits _)
    intro y hy
    have hy' : IsIntegral R y := ⟨p, hm, by
      change aeval y p = 0
      rw [← aeval_map_algebraMap (integralClosure R D)]
      exact (mem_rootSet'.mp hy).2⟩
    exact ⟨⟨y, hy'⟩, rfl⟩
  have hu : u a ∈ p.rootSet Ω := by
    refine mem_rootSet'.mpr ⟨(hm.map _).ne_zero, ?_⟩
    rw [aeval_algHom_apply, minpoly.aeval, map_zero]
  rw [← hs.image_rootSet_of_map_ne_zero ρ (hm.map _).ne_zero] at hu
  obtain ⟨y, hy, he⟩ := hu
  have hy' : (y : D) ∈ Set.range fun i : E →ₐ[K] D => i (algebraMap A E a) := by
    rw [Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly,
      minpoly.isIntegrallyClosed_eq_field_fractions K E ha]
    refine mem_rootSet'.mpr ⟨((hm.map _).map _).ne_zero, ?_⟩
    rw [aeval_map_algebraMap]
    change aeval ((integralClosure R D).val y) p = 0
    rw [aeval_algHom_apply, (mem_rootSet'.mp hy).2, map_zero]
  obtain ⟨i, hi⟩ := hy'
  exact ⟨i, (congrArg ρ (show integralMap i a = y from Subtype.ext hi)).trans he⟩

end TorsionFields.Geometry.CoprimeLifting

#print axioms TorsionFields.Geometry.CoprimeLifting.tensor_isField
#print axioms TorsionFields.Geometry.CoprimeLifting.specializes
