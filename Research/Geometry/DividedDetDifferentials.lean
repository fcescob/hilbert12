import Research.Geometry.DividedDetCoordinates
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The divided differentials themselves form a basis, not just their matrix in
one choice of coordinates. -/

namespace TorsionFields.Geometry.DividedDet

open IntermediateField KaehlerDifferential

variable {ι K L : Type*} [Field K] [Field L] [Algebra K L] (p : ℕ) [CharP L p]

/-- Differentials of p-generators span the Kähler module. -/
lemma span_differentials_of_adjoin (t : ι → L)
    (hgen : adjoin K (Set.range t ∪ Set.range (fun z : L => z ^ p)) = ⊤) :
    Submodule.span L (Set.range (fun i => D K L (t i))) = ⊤ := by
  apply top_unique
  rw [← span_range_derivation K L, Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  have hx : x ∈ adjoin K (Set.range t ∪ Set.range (fun z : L => z ^ p)) := by
    rw [hgen]; exact mem_top
  induction hx using IntermediateField.adjoin_induction with
  | mem y hy =>
    rcases hy with ⟨i, rfl⟩ | ⟨z, rfl⟩
    · exact Submodule.subset_span (Set.mem_range_self i)
    · rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul L, CharP.cast_eq_zero, zero_smul]
      exact zero_mem _
  | algebraMap c => rw [Derivation.map_algebraMap]; exact zero_mem _
  | add _ _ _ _ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
  | mul _ _ _ _ h₁ h₂ =>
    rw [Derivation.leibniz]
    exact add_mem (Submodule.smul_mem _ _ h₂) (Submodule.smul_mem _ _ h₁)
  | inv _ _ h => rw [Derivation.leibniz_inv]; exact Submodule.smul_mem _ _ h

variable [Fact p.Prime] [Fintype ι] [DecidableEq ι]

/-- A p-generating frame with dual partials stays a basis when replaced by
`tᵢ^(p-1) dtᵢ + dgᵢ`, in the actual Kähler module. -/
theorem exists_divided_basis_of_adjoin (t g : ι → L) (d : ι → Derivation K L L)
    (hgen : adjoin K (Set.range t ∪ Set.range (fun z : L => z ^ p)) = ⊤)
    (hd : ∀ i j, d j (t i) = if i = j then 1 else 0) :
    ∃ b : Module.Basis ι L (KaehlerDifferential K L),
      ∀ i, b i = t i ^ (p - 1) • D K L (t i) + D K L (g i) := by
  let v (i : ι) := t i ^ (p - 1) • D K L (t i) + D K L (g i)
  let f : KaehlerDifferential K L →ₗ[L] (ι → L) :=
    LinearMap.pi fun j => (d j).liftKaehlerDifferential
  have he : Matrix.of (f ∘ v) = Matrix.diagonal (fun i => t i ^ (p - 1)) +
      Matrix.of (fun i j => d j (g i)) := by
    ext i j
    by_cases h : i = j <;>
      simp [v, f, LinearMap.pi_apply, Derivation.liftKaehlerDifferential_comp_D, hd, h]
  have hdet : (Matrix.of (f ∘ v)).det ≠ 0 := by
    rw [he]
    exact divided_det_ne_zero_of_adjoin p t g d hgen hd
  have hv : LinearIndependent L v :=
    LinearIndependent.of_comp f (Matrix.linearIndependent_rows_of_det_ne_zero hdet)
  have hs := span_differentials_of_adjoin p t hgen
  have : Module.Finite L (KaehlerDifferential K L) :=
    ⟨Submodule.fg_def.mpr ⟨_, Set.finite_range _, hs⟩⟩
  have hdim := le_antisymm hv.fintype_card_le_finrank (finrank_le_of_span_eq_top hs)
  exact ⟨Module.Basis.mk hv (hv.span_eq_top_of_card_eq_finrank' hdim).ge,
    fun _ => Module.Basis.mk_apply ..⟩

omit [DecidableEq ι] in
/-- Coordinate-free nonvanishing for any separating transcendence basis. -/
theorem exists_divided_basis_of_separable {t : ι → L} (ht : AlgebraicIndependent K t)
    [Algebra.IsSeparable (adjoin K (Set.range t)) L] (g : ι → L) :
    ∃ b : Module.Basis ι L (KaehlerDifferential K L),
      ∀ i, b i = t i ^ (p - 1) • D K L (t i) + D K L (g i) := by
  classical
  obtain ⟨d, hd⟩ := exists_partials_of_separable ht
  exact exists_divided_basis_of_adjoin p t g d (adjoin_powers_eq_top_of_separable p K t) hd

#print axioms exists_divided_basis_of_separable

end TorsionFields.Geometry.DividedDet
