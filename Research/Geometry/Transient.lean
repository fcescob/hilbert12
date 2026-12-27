import Research.Geometry.GeometricBound
import Research.Geometry.StableClosureImage
import Research.Geometry.LocalProductsCriterion
import Research.Geometry.LocalPowers
import Research.Geometry.MovingAction

/-! Passing from the stable subsystem to the whole model. Bounded exponent
settles every individual local kernel. Infinitely many nontrivial local images
would still be an obstruction, so the exact residual test is cofinite. -/
noncomputable section
namespace TorsionFields.Geometry.Model
open AlgebraicGeometry IntermediateField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] (Y : Model K) [IsProper Y.π]
  {S : Set (Row K)}

omit [NumberField K] in
private lemma fixes_restriction (L : IntermediateField K ℂ) (hL : L ≤ KAb K) (σ : Gal(ℂ/K)) :
    Fixes (AlgEquiv.restrictNormalHom (KAb K) σ) L ↔ ∀ z ∈ L, σ z = z := by
  refine ⟨fun h z hz => ?_,fun h x hx => Subtype.ext ?_⟩
  · let x : KAb K := ⟨z,hL hz⟩
    exact (σ.restrictNormal_apply (KAb K) x).symm.trans (congrArg Subtype.val (h x hz))
  · rw [AlgEquiv.restrictNormalHom_apply,h _ hx]

/-- One exponent works over the stabilized image, even if some of the original
operators collapse entire components into other components. -/
theorem exists_relative_exponent : ∃ n : ℕ, 0 < n ∧ ∀ u : IdeleGroup K,
    recKOn Y.stableSubsystem.model.finiteField_le_KAb u = 1 →
      recKOn Y.finiteField_le_KAb u ^ n = 1 := by
  obtain ⟨n,hn⟩ := Y.exists_finiteField_exponent_over_stableImage
  refine ⟨n.factorial,Nat.factorial_pos _,fun u hu => ?_⟩
  obtain ⟨σ,hσ⟩ := complex_restrict_surjective (KAb K) (recK K u)
  rw [recKOn_eq_one_iff,← hσ,fixes_restriction _ Y.stableSubsystem.model.finiteField_le_KAb,
    Y.stableSubsystem_finiteField] at hu
  rw [← map_pow,recKOn_eq_one_iff,map_pow,← hσ,← map_pow]
  exact (fixes_restriction _ Y.finiteField_le_KAb _).mpr (hn σ hu)

/-- The non-surjective part cannot create an infinite image of a single block
when the stable model has finite image there. -/
theorem finite_block_over_stableImage (v : Place ℚ)
    (h : Finite ((blockKernel S v).map (recKOn Y.stableSubsystem.model.finiteField_le_KAb))) :
    Finite ((blockKernel S v).map (recKOn Y.finiteField_le_KAb)) := by
  let G := (blockKernel S v).map (recKOn Y.stableSubsystem.model.finiteField_le_KAb)
  obtain ⟨n,hn,hN⟩ := Y.exists_relative_exponent
  apply blockKernel_finite_map_of_pow_eq_one _ _ _ (Nat.mul_pos (Nat.card_pos (α := G)) hn)
  intro x hx
  rw [pow_mul,← map_pow]
  apply hN
  rw [map_pow]
  let g : G := ⟨_,Subgroup.mem_map.mpr ⟨x,hx,rfl⟩⟩
  exact congrArg Subtype.val (pow_card_eq_one' (x := g))

/-- The cofinite test can be made directly on points and actual ideal
operators. No connected-component truncation of the local kernels is made. -/
theorem finiteOver_iff_cofinite_fixing (hS : ∀ B ∈ S, B = Set.univ ∨ HalfRow B)
    (hc : FiniteOver Y.stableSubsystem.model.finiteField (rowFields S)) :
    FiniteOver Y.finiteField (rowFields S) ↔
    ∀ᶠ v in cofinite, ∀ u ∈ blockKernel S v, ∀ M : MovingIdeals u,
      ∀ P : Y.Pt ℂ, Y.FiniteOrbit P → ∀ᶠ n in atTop, Y.act (M.a n) P = P := by
  have h := (finiteOver_rowFields_iff_finite_blockKernel
    Y.stableSubsystem.model.finiteField_le_KAb hS).mp hc
  rw [finiteOver_rowFields_iff_finite_blockKernel Y.finiteField_le_KAb hS,
    and_iff_right (fun v => Y.finite_block_over_stableImage v (h.1 v))]
  refine eventually_congr (Eventually.of_forall fun v => ?_)
  rw [Subgroup.map_eq_bot_iff]
  constructor
  · intro hu u hU M P hp
    exact (Y.fixes_iff_eventually_act M).mp ((recKOn_eq_one_iff _ _).mp (hu hU))
      P (Y.defined_of_finiteOrbit hp) hp
  · intro hf u hu
    obtain ⟨M⟩ := movingIdeals_nonempty u
    exact (recKOn_eq_one_iff _ _).mpr ((Y.fixes_iff_eventually_act M).mpr fun P _ => hf u hu M P)

/-- Once a product lies in the stable field, the residual cofinite test is
exactly the assertion that removing surjectivity costs only a finite factor. -/
theorem finite_over_stable_iff (hS : ∀ B ∈ S, B = Set.univ ∨ HalfRow B)
    (hc : FiniteOver Y.stableSubsystem.model.finiteField (rowFields S))
    (hle : rowFields S ≤ Y.stableSubsystem.model.finiteField) :
    FiniteOver Y.finiteField Y.stableSubsystem.model.finiteField ↔
    ∀ᶠ v in cofinite, ∀ u ∈ blockKernel S v, ∀ M : MovingIdeals u,
      ∀ P : Y.Pt ℂ, Y.FiniteOrbit P → ∀ᶠ n in atTop, Y.act (M.a n) P = P := by
  rw [← Y.finiteOver_iff_cofinite_fixing hS hc]
  exact ⟨fun h => h.trans hc Y.finiteField_le_KAb Y.stableSubsystem.model.finiteField_le_KAb
    (rowFields_le_KAb _),fun h => h.trans (.of_le hle) Y.finiteField_le_KAb (rowFields_le_KAb _)
      Y.stableSubsystem.model.finiteField_le_KAb⟩

#print axioms exists_relative_exponent
#print axioms finite_block_over_stableImage
#print axioms finite_over_stable_iff
end TorsionFields.Geometry.Model
