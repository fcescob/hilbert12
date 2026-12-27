import Universal.ShortTransfer
import SignedRay.Generators

noncomputable section
namespace TorsionFields.Budget
open Module NumberField
open scoped Classical nonZeroDivisors

/-- Small representatives for ordinary ideal classes, with the total norm cost of
those needed to generate the class group. -/
theorem short_support {F : Type} [Field F] [NumberField F] {b D : ℕ}
    (hd : finrank ℚ F ≤ b) (hδ : SignedRay.delta F ≤ D) :
    ∃ (C : Finset (ClassGroup (𝓞 F))) (I : ClassGroup (𝓞 F) → (Ideal (𝓞 F))⁰),
      C.card ≤ Nat.clog 2 D + b ∧ Subgroup.closure (C : Set (ClassGroup (𝓞 F))) = ⊤ ∧
      (∀ c, ClassGroup.mk0 (I c) = c) ∧
      ∏ c ∈ C, Ideal.absNorm (I c).val ≤ D ^ (Nat.clog 2 D + b) := by
  have hD := (SignedRay.delta_pos F).trans_le hδ
  choose I hi hb using SignedRay.small_class F
  have hinj : Function.Injective I := Function.LeftInverse.injective (g := ClassGroup.mk0) hi
  have hs (c) : Ideal.absNorm (I c).val ≤ Nat.sqrt D := by
    rw [← Real.nat_floor_real_sqrt_eq_nat_sqrt]
    exact (Nat.le_floor_iff (Real.sqrt_nonneg _)).mpr
      ((hb c).trans (Real.sqrt_le_sqrt (Nat.cast_le.mpr hδ)))
  have hcard : Nat.card (ClassGroup (𝓞 F)) ≤ 2 ^ (Nat.clog 2 D + b) := by
    rw [Nat.card_eq_fintype_card, pow_add]
    refine (SignedRay.Effective.count_ideals I hinj (Nat.sqrt_pos.mpr hD) hs).trans ?_
    exact Nat.mul_le_mul ((Nat.sqrt_le' D).trans (Nat.le_pow_clog (by decide) D))
      (Nat.pow_le_pow_right (by decide) hd)
  obtain ⟨C, hc, ht⟩ := SignedRay.Effective.few_generators hcard
  refine ⟨C, I, hc, ht, hi, ?_⟩
  have hsD : Nat.sqrt D ≤ D :=
    (Nat.le_self_pow (by decide : (2 : ℕ) ≠ 0) _).trans (Nat.sqrt_le' D)
  refine (Finset.prod_le_prod (fun c _ => (hs c).trans hsD)).trans ?_
  rw [Finset.prod_const]
  exact Nat.pow_le_pow_right hD hc

/-- Converting the different bound for a cyclotomic extension of relative degree
`a` and order `m` to the discriminant cutoff used in the level estimate. -/
theorem cyclotomic_discr_arith {r d m a Δ : ℕ} (hr : 2 ≤ r) (_hd : 1 ≤ d)
    (hm₀ : 0 < m) (hm : m ≤ r) (_ha₀ : 0 < a) (ha : a ≤ r) (hΔ : 0 < Δ) :
    m ^ (d * a) * Δ ^ a ≤ Δ ^ r * 2 ^ (d * r * (r - 1)) := by
  have hrpow : r ≤ 2 ^ (r - 1) := by
    have : r - 1 < 2 ^ (r - 1) := Nat.lt_two_pow_self
    omega
  rw [mul_comm (m ^ (d * a))]
  refine Nat.mul_le_mul (Nat.pow_le_pow_right hΔ ha) ?_
  calc
    m ^ (d * a) ≤ m ^ (d * r) := Nat.pow_le_pow_right hm₀ (Nat.mul_le_mul_left d ha)
    _ ≤ (2 ^ (r - 1)) ^ (d * r) := Nat.pow_le_pow_left (hm.trans hrpow) _
    _ = 2 ^ (d * r * (r - 1)) := by rw [← pow_mul, Nat.mul_comm (r - 1)]

end TorsionFields.Budget
