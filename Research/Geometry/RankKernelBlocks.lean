import Research.Geometry.RankData
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Localization.Module

/-! Multiplicative independence survives disjoint nontrivial block relations. -/
noncomputable section
namespace TorsionFields.Geometry.RankTest

variable {A B D : Type*} [CommGroup A] [CommGroup B] [Field D] {k m r : ℕ}

/-- Use a separate integral relation on each block. A relation between the resulting
rows would multiply every exponent of a block by the same integer. -/
theorem independent_kernel_blocks (τ : Fin k → A →* Dˣ)
    (hτ : ∀ n : ℕ, ∃ x : Fin n → A, Independent (fun i j => (τ j (x i) : D)))
    (θ : A →* B) (hθ : ∀ x : Fin m → A, ∃ b : Fin m → ℤ, b ≠ 0 ∧
      (∏ i, θ (x i) ^ b i) = 1) (r : ℕ) :
    ∃ y : Fin r → A, Independent (fun i j => (τ j (y i) : D)) ∧ ∀ i, θ (y i) = 1 := by
  obtain ⟨x, hx⟩ := hτ (r * m)
  let e : Fin r × Fin m ≃ Fin (r * m) := finProdFinEquiv
  choose b hb hbθ using fun i : Fin r => hθ (fun l => x (e (i, l)))
  let y (i : Fin r) := ∏ l, x (e (i, l)) ^ b i l
  refine ⟨y, ⟨fun i j => (τ j (y i)).ne_zero, ?_⟩, ?_⟩
  · intro a ha
    let c (u : Fin (r * m)) (j : Fin k) := b (e.symm u).1 (e.symm u).2 * a (e.symm u).1 j
    have hc : c = 0 := by
      apply hx.eq_zero
      rw [← e.prod_comp, Fintype.prod_prod_type, ← ha]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Finset.prod_comm]
      simp only [c, e.symm_apply_apply, y, map_prod, map_zpow, Units.coe_prod,
        Units.val_zpow_eq_zpow_val, zpow_mul, Finset.prod_zpow]
    funext i j
    by_contra hij
    apply hb i
    funext l
    have h := congrFun (congrFun hc (e (i, l))) j
    simp only [c, e.symm_apply_apply, Pi.zero_apply] at h
    exact (mul_eq_zero.mp h).resolve_right hij
  · intro i
    simpa only [y, map_prod, map_zpow] using hbθ i

/-- A number field supplies an integral relation for every block longer than its degree. -/
theorem additive_block_relation [NumberField D] {p : ℕ} [Fact p.Prime]
    (ι : D →+* ℚ_[p]) (θ : A →* Multiplicative ℚ_[p])
    (hval : ∀ x : A, ∃ u : D, ι u = (θ x).toAdd)
    (x : Fin (Module.finrank ℚ D + 1) → A) :
    ∃ b : Fin (Module.finrank ℚ D + 1) → ℤ, b ≠ 0 ∧ (∏ i, θ (x i) ^ b i) = 1 := by
  choose u hu using fun i => hval (x i)
  have h : ¬ LinearIndependent ℤ u := by
    intro hi
    have hcard := ((LinearIndependent.iff_fractionRing ℤ ℚ).mp hi).fintype_card_le_finrank
    rw [Fintype.card_fin] at hcard
    exact Nat.not_succ_le_self _ hcard
  rw [Fintype.linearIndependent_iff] at h
  push Not at h
  obtain ⟨b, hb, i, hi⟩ := h
  refine ⟨b, fun h0 => hi (congrFun h0 i), Multiplicative.toAdd.injective ?_⟩
  simpa only [map_sum, map_zsmul, hu, map_zero, toAdd_prod, toAdd_zpow, toAdd_one]
    using congrArg ι hb

/-- An exact nontrivial relation on an augmented tuple of characters can be solved
for the first one: the remaining characters already have one independent row. -/
theorem monomial_of_relation (φ : A →* Dˣ) (τ : Fin k → A →* Dˣ)
    (hτ : ∃ x : Fin 1 → A, Independent (fun i j => (τ j (x i) : D)))
    (a : Fin (k + 1) → ℤ) (ha : a ≠ 0)
    (h : ∀ x : A, (∏ j, (Fin.cons (α := fun _ => A →* Dˣ) φ τ j) x ^ a j) = 1) :
    ∃ (b : ℕ) (c : Fin k → ℤ), 0 < b ∧ ∀ x : A, φ x ^ b = ∏ j, τ j x ^ c j := by
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ] at h
  have h0 : a 0 ≠ 0 := by
    intro hz
    obtain ⟨x, hx⟩ := hτ
    have ht : (fun (_ : Fin 1) (j : Fin k) => a j.succ) = 0 := by
      apply hx.eq_zero
      simpa only [Fin.prod_univ_one, hz, zpow_zero, one_mul, Units.coe_prod,
        Units.val_zpow_eq_zpow_val, Units.val_one] using congrArg Units.val (h (x 0))
    apply ha
    funext j
    refine Fin.cases hz (fun l => ?_) j
    exact congrFun (congrFun ht 0) l
  rcases lt_or_gt_of_ne h0 with hn | hp
  · refine ⟨(a 0).natAbs, fun j => a j.succ, Int.natAbs_pos.mpr h0, fun x => ?_⟩
    rw [← zpow_natCast, Int.natCast_natAbs, abs_of_neg hn, zpow_neg]
    exact mul_eq_one_iff_inv_eq.mp (h x)
  · refine ⟨(a 0).natAbs, fun j => -a j.succ, Int.natAbs_pos.mpr h0, fun x => ?_⟩
    rw [← zpow_natCast, Int.natCast_natAbs, abs_of_pos hp]
    simp only [zpow_neg, Finset.prod_inv_distrib]
    exact mul_eq_one_iff_eq_inv.mp (h x)

#print axioms independent_kernel_blocks
#print axioms additive_block_relation
#print axioms monomial_of_relation

end TorsionFields.Geometry.RankTest
