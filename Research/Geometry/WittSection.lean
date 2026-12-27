import Research.Geometry.WittSectionRing
import Research.Geometry.InverseEvaluation
import Research.Geometry.SmoothParametersScheme

/-! Frobenius-equivariant Witt sections through smooth points of the special fiber. -/
noncomputable section
namespace TorsionFields.Geometry.Disk
open AlgebraicGeometry CategoryTheory IsLocalRing ReturnComparison

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [Finite k]
  {X : Scheme.{0}} {π : X ⟶ Spec (.of ℤ_[p])} [LocallyOfFiniteType π]
  {f : X ⟶ X} {y : Spec (.of k) ⟶ X}

/-- The given `k`-point lifts over `W(k)` with Frobenius acting through its coefficients.
The construction uses only the stalk at that point, even when `X` is not proper. -/
theorem Reduces.exists_wittSection (h : Reduces π f (p : ℤ_[p]) p)
    (hy : y ≫ π = sp ((ZMod.castHom (dvd_refl p) k).comp PadicInt.toZMod))
    (hs : y (closedPoint k) ∈ π.smoothLocus) :
    ∃ z : Spec (.of (WittVector p k)) ⟶ X,
      z ≫ π = sp (WittDVR.padicHom p k) ∧ sp WittVector.constantCoeff ≫ z = y ∧
      z ≫ f = sp (WittVector.frobeniusEquiv p k).toRingHom ≫ z := by
  let x := y (closedPoint k)
  have hx : (p : ℤ_[p]) ∈ (π x).asIdeal := by
    change (p : ℤ_[p]) ∈ ((y ≫ π) (closedPoint k)).asIdeal
    rw [hy]
    change ((ZMod.castHom (dvd_refl p) k).comp PadicInt.toZMod) (p : ℤ_[p]) ∈ maximalIdeal k
    rw [map_natCast, CharP.cast_eq_zero k p]
    exact Ideal.zero_mem _
  obtain ⟨hfix, -, -, hg, hpow⟩ := h.special hx
  have hi : (stalkBase π x).FormallySmooth :=
    (stalkBase_essFiniteType_formallySmooth (Scheme.Hom.mem_smoothLocus.mp hs)).2
  have he : (sectionEval y x rfl).comp (stalkBase π x) =
      (ZMod.castHom (dvd_refl p) k).comp PadicInt.toZMod := by
    apply sp_inj
    rw [sp_comp, sp_stalkBase, ← Category.assoc, sp_sectionEval, hy]
  obtain ⟨d, hd, hr, hσ⟩ := exists_equivariant_wittLift (stalkBase π x) hi
    (loop f x hfix) hg hpow (sectionEval y x rfl) he
  refine ⟨sp d ≫ X.fromSpecStalk x, ?_, ?_, ?_⟩
  · rw [Category.assoc, ← sp_stalkBase, ← sp_comp, hd]
  · rw [← Category.assoc, ← sp_comp, hr, sp_sectionEval]
  · rw [Category.assoc, ← loop_fromSpecStalk f x hfix, ← Category.assoc]
    change (sp d ≫ sp (loop f x hfix)) ≫ _ = _
    rw [← sp_comp, hσ, sp_comp, Category.assoc]

#print axioms Reduces.exists_wittSection
end TorsionFields.Geometry.Disk
