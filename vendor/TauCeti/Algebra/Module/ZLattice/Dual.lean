/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.Algebra.Module.ZLattice.Dual. -/
module

public import Mathlib
public import TauCeti.Algebra.Module.ZLattice.Basic
public import TauCeti.Analysis.InnerProductSpace.Nondegenerate
public import TauCeti.Topology.Algebra.Module.Submodule

public section

open Module Submodule

open LinearMap (BilinForm)

open scoped RealInnerProductSpace

universe u

namespace ZLattice

variable {E : Type u} {F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The dual lattice of `L : Submodule ℤ E`: the vectors whose inner product with every vector of
`L` is an integer. It is Mathlib's `BilinForm.dualSubmodule` of the inner product. -/
noncomputable def dual (L : Submodule ℤ E) : Submodule ℤ E :=
  BilinForm.dualSubmodule (innerₗ E) L

theorem dual_def (L : Submodule ℤ E) : dual L = BilinForm.dualSubmodule (innerₗ E) L :=
  (rfl)

/-- A vector lies in the dual lattice exactly when its inner product with every vector of `L` is
an integer. -/
@[simp]
theorem mem_dual {L : Submodule ℤ E} {x : E} : x ∈ dual L ↔ ∀ y ∈ L, ∃ m : ℤ, ⟪x, y⟫ = m := by
  simp only [dual_def, BilinForm.mem_dualSubmodule, Submodule.mem_one, innerₗ_apply_apply,
    algebraMap_int_eq, eq_intCast, eq_comm]

/-- `L` lies in the dual of `M` if and only if `M` lies in the dual of `L`: both say that `L` and
`M` pair integrally. -/
theorem le_dual_comm {L M : Submodule ℤ E} : L ≤ dual M ↔ M ≤ dual L := by
  have h : BilinForm.flip (innerₗ E) = innerₗ E := flip_innerₗ E
  rw [dual_def, dual_def, ← BilinForm.le_flip_dualSubmodule, h]

/-- Every lattice is contained in the dual of its dual. Equality holds for a discrete lattice in a
finite-dimensional space, `dual_dual`. -/
theorem le_dual_dual (L : Submodule ℤ E) : L ≤ dual (dual L) :=
  le_dual_comm.mpr le_rfl

/-- A vector orthogonal to a lattice lies in its dual lattice, its inner products with the lattice
being `0`. -/
theorem mem_dual_of_mem_orthogonal_span {L : Submodule ℤ E} {x : E}
    (hx : x ∈ (span ℝ (L : Set E))ᗮ) : x ∈ dual L :=
  mem_dual.mpr fun _ hy ↦ ⟨0, by
    rw [Submodule.inner_left_of_mem_orthogonal (subset_span hy) hx, Int.cast_zero]⟩

/-- The dual of the `ℤ`-span of an `ℝ`-basis is the `ℤ`-span of the dual basis for the inner
product. -/
theorem dual_span_basis {ι : Type*} [Finite ι] [DecidableEq ι] (b : Basis ι ℝ E) :
    dual (span ℤ (Set.range b)) =
      span ℤ (Set.range (BilinForm.dualBasis (innerₗ E) TauCeti.nondegenerate_inner b)) :=
  BilinForm.dualSubmodule_span_of_basis (innerₗ E) TauCeti.nondegenerate_inner b

section

variable {ι : Type*} [Fintype ι]

/-- The linear equivalence from integer coordinates to the lattice spanned by `o`. -/
noncomputable def _root_.OrthonormalBasis.latticeEquiv (o : OrthonormalBasis ι ℝ E) :
    (ι → ℤ) ≃ₗ[ℤ] Submodule.span ℤ (Set.range o.toBasis) :=
  (o.toBasis.restrictScalars ℤ).equivFun.symm

/-- The lattice equivalence is the inverse coordinate map of the restricted basis. -/
theorem _root_.OrthonormalBasis.latticeEquiv_def (o : OrthonormalBasis ι ℝ E) :
    o.latticeEquiv = (o.toBasis.restrictScalars ℤ).equivFun.symm := (rfl)

/-- The real coordinates of an integer lattice vector are its integer coordinates cast to `ℝ`. -/
@[simp↓]
theorem _root_.OrthonormalBasis.repr_latticeEquiv (o : OrthonormalBasis ι ℝ E)
    (n : ι → ℤ) (i : ι) : o.repr (o.latticeEquiv n : E) i = (n i : ℝ) := by
  rw [← o.coe_toBasis_repr_apply, o.latticeEquiv_def, Basis.repr_restrictScalars_equivFun_symm,
    eq_intCast]

end

/-- The `ℤ`-span of an orthonormal basis is its own dual. -/
@[simp]
theorem dual_span_orthonormalBasis {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) :
    dual (span ℤ (Set.range b)) = span ℤ (Set.range b) := by
  classical
  have hb :
      BilinForm.dualBasis (innerₗ E) TauCeti.nondegenerate_inner b.toBasis = ⇑b := by
    rw [BilinForm.dualBasis_eq_iff]
    intro i j
    rw [innerₗ_apply_apply, OrthonormalBasis.coe_toBasis, b.inner_eq_ite]
    simp only [eq_comm]
  rw [← b.coe_toBasis, dual_span_basis, hb, b.coe_toBasis]

/-- The dual of the pullback of a lattice along a continuous linear equivalence `e` is the
pullback of the dual along the adjoint of `e⁻¹`. Read through images, the dual of `A L` is
`(A⁻¹)ᵀ L^∨` for a linear automorphism `A`. -/
@[simp]
theorem dual_comap_continuousLinearEquiv [CompleteSpace E] [CompleteSpace F] (L : Submodule ℤ E)
    (e : F ≃L[ℝ] E) :
    dual (ZLattice.comap ℝ L e.toLinearMap) =
      ZLattice.comap ℝ (dual L) (ContinuousLinearMap.adjoint (e.symm : E →L[ℝ] F)).toLinearMap := by
  ext x
  simp only [mem_comap, mem_dual, LinearEquiv.coe_toLinearMap,
      ContinuousLinearEquiv.coe_toLinearEquiv,
    ContinuousLinearMap.coe_coe]
  refine ⟨fun h y hy ↦ ?_, fun h z hz ↦ ?_⟩
  · obtain ⟨m, hm⟩ := h (e.symm y) (by simpa using hy)
    exact ⟨m, by rwa [ContinuousLinearMap.adjoint_inner_left]⟩
  · obtain ⟨m, hm⟩ := h (e z) hz
    exact ⟨m, by simpa [ContinuousLinearMap.adjoint_inner_left] using hm⟩

section Subspace

variable (K : Submodule ℝ E)

/-- For a lattice `L` contained in a subspace `K`, the dual of `L` taken inside `K` is the
ambient dual `L^∨` intersected with `K`. -/
theorem dual_comap_subtype_of_le {L : Submodule ℤ E} (h : L ≤ K.restrictScalars ℤ) :
    dual (ZLattice.comap ℝ L K.subtype) = ZLattice.comap ℝ (dual L) K.subtype := by
  ext x
  simp only [mem_comap, mem_dual, Submodule.coe_subtype, Submodule.coe_inner]
  exact ⟨fun hx y hy ↦ hx ⟨y, h hy⟩ hy, fun hx y hy ↦ hx y hy⟩

end Subspace

section FiniteDimensional

variable [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]

instance : DiscreteTopology (dual L) := by
  obtain ⟨ι, _, _, b, rfl⟩ := exists_basis_span_eq ℝ L
  rw [dual_span_basis]
  infer_instance

instance : IsZLattice ℝ (dual L) where
  span_top := by
    obtain ⟨ι, _, _, b, rfl⟩ := exists_basis_span_eq ℝ L
    rw [dual_span_basis]
    exact ZSpan.span_top _

omit [IsZLattice ℝ L] in

/-- The dual of the dual of a discrete lattice in a finite-dimensional space is the lattice. -/
@[simp]
theorem dual_dual : dual (dual L) = L := by
  -- The lattice is full in its real span `K`, where the dual-basis description applies.
  set K := span ℝ (L : Set E)
  let L' : Submodule ℤ K := ZLattice.comap ℝ L K.subtype
  have key : dual (dual L') = L' := by
    obtain ⟨ι, _, _, b, hb⟩ := exists_basis_span_eq ℝ L'
    rw [← hb]
    exact BilinForm.dualSubmodule_dualSubmodule_of_basis (innerₗ K)
      TauCeti.nondegenerate_inner TauCeti.isSymm_innerₗ b
  refine le_antisymm (fun y hy ↦ ?_) (le_dual_dual L)
  replace hy := mem_dual.mp hy
  -- `y` lies in `K`: a vector `u` orthogonal to `K` lies in `L^∨` with all its real multiples.
  have hyK : y ∈ K := by
    rw [← Submodule.orthogonal_orthogonal K, Submodule.mem_orthogonal]
    intro u hu
    by_contra h0
    obtain ⟨m, hm⟩ := hy ((2 * inner ℝ u y)⁻¹ • u)
      (mem_dual_of_mem_orthogonal_span (Submodule.smul_mem _ _ hu))
    rw [real_inner_smul_right, real_inner_comm u y] at hm
    have : (m : ℝ) * 2 = 1 := by
      rw [← hm]
      field_simp
    have : m * 2 = 1 := by exact_mod_cast this
    omega
  -- Then `y` lies in `dual (dual L') = L'`, since `L'^∨ = L^∨ ∩ K`.
  have hyL : (⟨y, hyK⟩ : K) ∈ L' := by
    rw [← key, mem_dual]
    intro z hz
    rw [dual_comap_subtype_of_le K subset_span] at hz
    obtain ⟨m, hm⟩ := hy z hz
    exact ⟨m, by simpa using hm⟩
  simpa using (ZLattice.mem_comap ℝ L K.subtype).mp hyL

end FiniteDimensional

end ZLattice
