import Research.Geometry.WittDVR
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.RingTheory.Valuation.Integral

/-! Embedding finite-residue Witt vectors into the integers of a normed algebraic closure. -/
noncomputable section
namespace TorsionFields.Geometry.WittDVR

variable (p : ℕ) [Fact p.Prime]

private lemma norm_le_one_of_integral {x : PadicAlgCl p} (hx : IsIntegral ℤ_[p] x) :
    ‖x‖ ≤ 1 := by
  let v := NormedField.valuation (K := PadicAlgCl p)
  have h (a : ℤ_[p]) : algebraMap ℤ_[p] (PadicAlgCl p) a ∈ v.integer := by
    change ‖algebraMap ℤ_[p] (PadicAlgCl p) a‖ ≤ 1
    rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p], norm_algebraMap', PadicInt.algebraMap_apply,
      ← PadicInt.norm_def]
    exact PadicInt.norm_le_one a
  let := ((algebraMap ℤ_[p] (PadicAlgCl p)).codRestrict v.integer h).toAlgebra
  have : IsScalarTower ℤ_[p] v.integer (PadicAlgCl p) := .of_algebraMap_eq fun _ => rfl
  exact (Valuation.integer.integers v).isIntegral_iff_v_le_one.mp hx.tower_top

variable (k : Type*) [Field k] [CharP k p] [Finite k]

/-- The embedding respects the canonical copy of the `p`-adic integers. -/
theorem exists_padicAlgCl_embedding :
    ∃ i : WittVector p k →ₐ[ℤ_[p]] PadicAlgCl p, Function.Injective i ∧ ∀ x, ‖i x‖ ≤ 1 := by
  have : Module.IsTorsionFree ℤ_[p] (PadicAlgCl p) :=
    .trans_faithfulSMul ℤ_[p] ℚ_[p] (PadicAlgCl p)
  let i : WittVector p k →ₐ[ℤ_[p]] PadicAlgCl p := IsAlgClosed.lift
  refine ⟨i, (injective_iff_map_eq_zero i).mpr ?_, fun x =>
    norm_le_one_of_integral p ((Algebra.IsIntegral.isIntegral x).map i)⟩
  intro x hx
  by_contra h
  obtain ⟨n, u, rfl⟩ := WittVector.exists_eq_pow_p_mul' x h
  rw [map_mul, map_pow, map_natCast] at hx
  exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))
    (u.isUnit.map i).ne_zero hx

/-- A normed algebraically closed coefficient field for the `p`-adic estimates. -/
theorem exists_normedField :
    ∃ (F : Type) (_ : NormedField F) (_ : CharZero F) (_ : IsAlgClosed F)
      (_ : NormedAlgebra ℚ_[p] F) (_ : IsUltrametricDist F) (i : WittVector p k →+* F),
      Function.Injective i ∧ ∀ x, ‖i x‖ ≤ 1 := by
  obtain ⟨i, hi, h⟩ := exists_padicAlgCl_embedding p k
  exact ⟨PadicAlgCl p, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    i.toRingHom, hi, h⟩

#print axioms exists_padicAlgCl_embedding
#print axioms exists_normedField
end TorsionFields.Geometry.WittDVR
