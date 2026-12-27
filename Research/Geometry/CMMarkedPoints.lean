import Research.Geometry.CMGoodModel
import Research.Geometry.CMClosedTorsion
import Lib.Shimura.AbelianScheme.FiniteMultiplication

/-! Simultaneous fields of definition of marked complex division points, and
order-scalar division without introducing new primes in the level. -/
noncomputable section
namespace TorsionFields.Geometry.CMModel
open AlgebraicGeometry CategoryTheory MonoidalCategory NumberField New New.Variety
set_option maxHeartbeats 1500000

/-- Adjoin the values on a finite set of generators of the kernel algebra,
then take the normal closure over the prescribed base field. -/
private theorem common_field_of_finite_algebra (K : Type) [Field K] [NumberField K] [Algebra K ℂ]
    {S I : Type} [CommRing S] [Module.Finite ℤ S] [Finite I] (α : I → S →+* ℂ) :
    ∃ (D : IntermediateField K ℂ) (_ : NumberField D) (_ : IsGalois K D),
      ∀ i s, α i s ∈ D := by
  obtain ⟨b, hb⟩ := Module.Finite.fg_top (R := ℤ) (M := S)
  let C := Set.range fun t : I × b => α t.1 t.2
  let U := IntermediateField.adjoin K C
  have : FiniteDimensional K U := IntermediateField.finiteDimensional_adjoin (by
    rintro z ⟨⟨i, s⟩, rfl⟩
    exact ((IsIntegral.of_finite ℤ s.val).map (α i).toIntAlgHom).tower_top)
  let D := IntermediateField.normalClosure K U ℂ
  have hn : IsNormalClosure K U D :=
    Algebra.IsAlgebraic.isNormalClosure_normalClosure (fun _ => IsAlgClosed.splits _)
  have : Normal K D := hn.normal
  refine ⟨D, NumberField.of_module_finite K D, ⟨⟩, fun i s => ?_⟩
  let M := (D.toSubalgebra.restrictScalars ℤ).toSubmodule.comap (α i).toIntAlgHom.toLinearMap
  have h : Submodule.span ℤ (b : Set S) ≤ M := Submodule.span_le.mpr fun t ht =>
    U.le_normalClosure (IntermediateField.subset_adjoin K C ⟨(i, ⟨t, ht⟩), rfl⟩)
  exact h (show s ∈ Submodule.span ℤ (b : Set S) by rw [hb]; trivial)

variable {E L : Type} [Field E] [CMType E] [Field L] [NumberField L] {η : L →+* ℂ}
  (G : GoodModel E L η)

/-- At each nonzero level a single finite Galois extension works for every
marked point. No compatibility between `K` and the embedding of `L` is needed. -/
theorem GoodModel.exists_marked_torsion_field (K : Type) [Field K] [NumberField K] [Algebra K ℂ]
    {n : ℕ} (hn : n ≠ 0) :
    ∃ (D : IntermediateField K ℂ) (_ : NumberField D) (_ : IsGalois K D),
      ∀ x : 𝟙_ _ ⟶ G.X, n • x = 0 →
        ∃ P : Spec (.of D) ⟶ G.A.left, specMap D.val.toRingHom ≫ P = x.left ≫ G.q.left := by
  obtain ⟨S, ι, ker⟩ := exists_finite_kernel_ring (f := n • 𝟙 G.A) (isFinite_nsmul_id G.A hn)
  have := ker.finite
  have : Module.Finite ℤ S := Module.Finite.trans (𝓞 L) S
  let I := {x : 𝟙_ _ ⟶ G.X // n • x = 0}
  have : Finite I := Nat.finite_of_card_ne_zero ((G.u.card_torsion hn).trans_ne (pow_ne_zero _ hn))
  have lift (x : I) : ∃ α : S →+* ℂ, specMap α ≫ ι.left = x.val.left ≫ G.q.left := by
    obtain ⟨z, hz⟩ := ker.exists_comp_eq (G.cartesian.pointEquiv x.val) (by
      rw [comp_nsmul, Category.comp_id, ← map_nsmul, x.property, map_zero])
    let t : Spec (.of ℂ) ⟶ Spec (.of S) := z.left
    refine ⟨(Spec.preimage t).hom, ?_⟩
    change Spec.map (Spec.preimage t) ≫ ι.left = _
    rw [Spec.map_preimage]
    exact congrArg CommaMorphism.left hz
  choose α hα using lift
  obtain ⟨D, _, _, hD⟩ := common_field_of_finite_algebra K α
  refine ⟨D, inferInstance, inferInstance, fun x hx => ?_⟩
  let i : I := ⟨x, hx⟩
  let β : S →+* D := (α i).codRestrict D (hD i)
  exact ⟨specMap β ≫ ι.left, by rw [← Spec.map_comp_assoc]; exact hα i⟩

/-- An automorphism fixing the chosen field of definition fixes the point on
`G.A`, not just its image in the underlying topological space. -/
theorem GoodModel.marked_torsion_fixed {K : Type} [Field K] [Algebra K ℂ]
    {D : IntermediateField K ℂ} [Normal K D] {n : ℕ}
    (factor : ∀ x : 𝟙_ _ ⟶ G.X, n • x = 0 →
      ∃ P : Spec (.of D) ⟶ G.A.left, specMap D.val.toRingHom ≫ P = x.left ≫ G.q.left)
    (γ : Gal(ℂ/K)) (fixes : γ.restrictNormal D = 1)
    (x : 𝟙_ _ ⟶ G.X) (hx : n • x = 0) :
    specMap γ.toRingHom ≫ x.left ≫ G.q.left = x.left ≫ G.q.left := by
  obtain ⟨P, hP⟩ := factor x hx
  have h : γ.toRingHom.comp D.val.toRingHom = D.val.toRingHom := RingHom.ext fun d => by
    change γ (d : ℂ) = d
    rw [← AlgEquiv.restrictNormal_apply D, fixes]
    rfl
  rw [← hP, ← Category.assoc, ModelDescent.spMap_comp_eq h]

/-- Divide by an arbitrary nonzero order scalar inside the same `n`-power
tower. First divide by its ideal norm, then apply the complementary scalar. -/
theorem GoodModel.exists_scalar_division_power {n : ℕ} (x : 𝟙_ _ ⟶ G.X) (hx : n • x = 0)
    {b : 𝓞 E} (hb : b ≠ 0) :
    ∃ (r : ℕ) (y : 𝟙_ _ ⟶ G.X), n ^ r • y = 0 ∧ b • y = x := by
  let d := (Ideal.span {b}).absNorm
  have hd : d ≠ 0 := by simpa [d]
  obtain ⟨a, ha⟩ : ∃ a : 𝓞 E, a * b = d :=
    Ideal.mem_span_singleton'.mp (Ideal.span {b}).absNorm_mem
  obtain ⟨z, hz, eq⟩ := power_torsion_divisible G.X n d hd x
    (AddCommGroup.mem_primaryComponent.mpr ⟨1, by simpa using hx⟩)
  obtain ⟨r, hr⟩ := AddCommGroup.mem_primaryComponent.mp hz
  exact ⟨r, a • z, by rw [smul_comm, hr, smul_zero],
    by rw [← mul_smul, mul_comm, ha, Nat.cast_smul_eq_nsmul, eq]⟩

#print axioms GoodModel.exists_marked_torsion_field
#print axioms GoodModel.marked_torsion_fixed
#print axioms GoodModel.exists_scalar_division_power
end TorsionFields.Geometry.CMModel
