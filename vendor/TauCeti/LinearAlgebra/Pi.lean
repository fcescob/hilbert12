/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.LinearAlgebra.Pi. -/
module

public import Mathlib
public import TauCeti.LinearAlgebra.Matrix.Block

/-- Multiplication by `x` on a product of algebras acts coordinatewise: it is
`LinearMap.piMap` of multiplication by the coordinates of `x`. -/
public theorem Algebra.lmul_pi {R ι : Type*} [CommSemiring R] {A : ι → Type*}
    [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)] (x : ∀ i, A i) :
    lmul R (∀ i, A i) x = LinearMap.piMap fun i ↦ lmul R (A i) (x i) := by
  ext
  simp

namespace LinearMap

/-- In the product bases `Pi.basis b` and `Pi.basis c`, the coordinatewise linear map
`LinearMap.piMap f` has the block-diagonal matrix whose blocks are the matrices of the `f i`.
The source and target modules, and hence the row and column index types of each block, may
differ. -/
public theorem toMatrix_piMap {R ι : Type*} [CommSemiring R] [Fintype ι] [DecidableEq ι]
    {M N : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)] {κ κ' : ι → Type*}
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    [∀ i, Finite (κ' i)]
    (b : ∀ i, Module.Basis (κ i) R (M i)) (c : ∀ i, Module.Basis (κ' i) R (N i))
    (f : ∀ i, M i →ₗ[R] N i) :
    toMatrix (Pi.basis b) (Pi.basis c) (piMap f) =
      Matrix.blockDiagonal' fun i ↦ toMatrix (b i) (c i) (f i) := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [toMatrix_apply', Pi.basis_apply, Matrix.blockDiagonal'_apply]
  split_ifs with h
  · subst h
    simp
  · simp [h]

/-- The determinant of the coordinatewise endomorphism `LinearMap.piMap f` of a finite dependent
product of finite free modules is the product of the determinants of the `f i`. This is the
dependent-family version of Mathlib's `LinearMap.det_pi`. -/
@[simp]
public theorem det_piMap {R ι : Type*} [CommRing R] [Fintype ι] {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] [∀ i, Module.Free R (M i)]
    [∀ i, Module.Finite R (M i)] (f : ∀ i, M i →ₗ[R] M i) :
    (piMap f).det = ∏ i, (f i).det := by
  classical
  let b (i : ι) := Module.Free.chooseBasis R (M i)
  rw [← det_toMatrix (Pi.basis b), toMatrix_piMap b b, Matrix.det_blockDiagonal']
  exact Finset.prod_congr rfl fun i _ ↦ det_toMatrix (b i) (f i)

end LinearMap
