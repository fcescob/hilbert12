import Universal.Forms

noncomputable section
open Finset Complex Hilbert12.Circular
open scoped Classical
namespace TorsionFields

section Circular
variable {m : ℕ} [NeZero m] {r s t : (ZMod m)ˣ → ℂ}

lemma cyc_pow (σ : RingAut ℂ) {ζ : ℂ} (hζ : ζ ^ m = 1) (a : ZMod m) :
    σ (ζ ^ a.val) = ζ ^ ((cyc m σ).val * a).val := by
  rw [map_pow, cyc_spec σ hζ, ← pow_mul]
  apply pow_eq_pow_of_modEq _ hζ
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, ZMod.natCast_zmod_val,
    ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

lemma circularR_ne_zero (hr : ∀ v, r v ≠ 0) (a : ZMod m) : R r a ≠ 0 :=
  prod_ne_zero_iff.mpr fun v _ => pow_ne_zero _ (hr v)

/-- The factor indexed by `v` measures the defect of equivariance of that root.
The inverse weight belongs to the *image* index. -/
theorem phaseOf_eq_prod (hr : ∀ v, r v ≠ 0) (σ : RingAut ℂ) :
    phaseOf r σ = ∏ v, (σ (r v) / r (cyc m σ * v)) ^ ((cyc m σ * v)⁻¹.val).val := by
  let c := cyc m σ
  have hden : R r 1 = ∏ v : (ZMod m)ˣ, r (c * v) ^ ((c * v)⁻¹.val).val := by
    symm
    unfold R
    simp only [one_mul]
    exact Fintype.prod_equiv (Equiv.mulLeft c) _ _ fun _ => rfl
  rw [phaseOf, div_eq_iff (circularR_ne_zero hr 1), hden, ← prod_mul_distrib]
  simp only [R, map_prod, map_pow]
  refine prod_congr rfl fun v _ => ?_
  have hw : c⁻¹.val * v⁻¹.val = (c * v)⁻¹.val := by
    rw [← Units.val_mul, mul_inv_rev, mul_comm]
  change σ (r v) ^ (c⁻¹.val * v⁻¹.val).val = (σ (r v) / r (c * v)) ^ _ * _
  rw [hw, div_pow, div_mul_cancel₀ _ (pow_ne_zero _ (hr _))]

lemma phaseOf_pow (hr : ∀ v, r v ≠ 0) (σ : RingAut ℂ)
    (heq : ∀ v, σ (r v ^ m) = r (cyc m σ * v) ^ m) : phaseOf r σ ^ m = 1 := by
  rw [phaseOf_eq_prod hr, ← prod_pow]
  refine prod_eq_one fun v _ => ?_
  rw [pow_right_comm, div_pow, ← map_pow, heq, div_self (pow_ne_zero _ (hr _)), one_pow]

lemma phaseOf_mul (r t : (ZMod m)ˣ → ℂ) (σ : RingAut ℂ) :
    phaseOf (fun v => r v * t v) σ = phaseOf r σ * phaseOf t σ := by
  simp only [phaseOf, R, mul_pow, prod_mul_distrib, map_mul, mul_div_mul_comm]

lemma phaseOf_eq_one_of_equivariant (ht : ∀ v, t v ≠ 0) (σ : RingAut ℂ)
    (he : ∀ v, σ (t v) = t (cyc m σ * v)) : phaseOf t σ = 1 := by
  rw [phaseOf_eq_prod ht]
  exact prod_eq_one fun v _ => by rw [he, div_self (ht _), one_pow]

/-- An arbitrary tuple of roots of unity contributes a trivial phase. -/
lemma phaseOf_eq_one_of_pow (ht : ∀ v, t v ^ m = 1) (σ : RingAut ℂ) : phaseOf t σ = 1 := by
  have hn (v) : t v ≠ 0 := fun h => by
    have := ht v
    rw [h, zero_pow (NeZero.ne m)] at this
    exact zero_ne_one this
  rw [phaseOf, div_eq_iff (circularR_ne_zero hn 1), one_mul]
  simp only [R, map_prod, one_mul]
  refine prod_congr rfl fun v _ => ?_
  rw [cyc_pow σ (ht v), ← mul_assoc, Units.mul_inv, one_mul]

/-- Changing any or all of the chosen roots does not affect the character. -/
theorem phaseOf_change (hr : ∀ v, r v ≠ 0) (h : ∀ v, s v ^ m = r v ^ m) (σ : RingAut ℂ) :
    phaseOf s σ = phaseOf r σ := by
  let u := fun v => s v / r v
  have hu (v) : u v ^ m = 1 := by
    dsimp [u]
    rw [div_pow, h, div_self (pow_ne_zero _ (hr _))]
  have hs : s = fun v => u v * r v := funext fun v => (div_mul_cancel₀ _ (hr v)).symm
  rw [hs, phaseOf_mul, phaseOf_eq_one_of_pow hu, one_mul]

/-- Multiplication of the radicands by equivariant `m`th powers, followed by
arbitrary choices of roots, leaves the phase unchanged. -/
theorem phaseOf_change_mul (hr : ∀ v, r v ≠ 0) (ht : ∀ v, t v ≠ 0)
    (h : ∀ v, s v ^ m = r v ^ m * t v ^ m) (σ : RingAut ℂ)
    (he : ∀ v, σ (t v) = t (cyc m σ * v)) : phaseOf s σ = phaseOf r σ := by
  have hn (v) : r v * t v ≠ 0 := mul_ne_zero (hr v) (ht v)
  rw [phaseOf_change hn (fun v => (h v).trans (mul_pow _ _ _).symm),
    phaseOf_mul, phaseOf_eq_one_of_equivariant ht σ he, mul_one]

variable (K : Type) [Field K] [Algebra K ℂ]

/-- Descent, with the character identified from the coefficient at one. -/
theorem phaseOf_descent (hr : ∀ v, r v ≠ 0)
    (heq : ∀ (σ : Gal(ℂ/K)) v, σ (r v ^ m) = r (cyc m σ.toRingEquiv * v) ^ m) :
    (∃ χ : Gal(ℂ/K) →* ℂ, ∀ σ, phaseOf r σ.toRingEquiv = χ σ) ∧
    ∀ σ : Gal(ℂ/K),
      (∀ a, σ (R r a) = phaseOf r σ.toRingEquiv ^ ((cyc m σ.toRingEquiv).val * a).val *
        R r ((cyc m σ.toRingEquiv).val * a)) ∧
      σ (∑ a, R r a) = ∑ a : ZMod m, phaseOf r σ.toRingEquiv ^ a.val * R r a := by
  let z := AddChar.zmodChar m (principal_primitive m).pow_eq_one
  have hz : Function.Injective z := fun a b ha =>
    ZMod.val_injective m ((principal_primitive m).pow_inj a.val_lt b.val_lt ha)
  have hroots (y : ℂ) (hy : y ^ m = 1) : ∃ a, z a = y := by
    obtain ⟨j,hj,h⟩ := (principal_primitive m).eq_pow_of_pow_eq_one hy
    refine ⟨(j : ZMod m), ?_⟩
    change principal m ^ (j : ZMod m).val = y
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hj, h]
  obtain ⟨χ,hχ⟩ := descent (lifted K) ((cyc m).comp (lifted K)) z hz hroots
    (fun σ a => cyc_pow σ.toRingEquiv (principal_primitive m).pow_eq_one a) r hr heq
  change ∀ σ : Gal(ℂ/K),
    (∀ a, σ (R r a) = χ σ ^ ((cyc m σ.toRingEquiv).val * a).val *
      R r ((cyc m σ.toRingEquiv).val * a)) ∧
    σ (∑ a, R r a) = ∑ a : ZMod m, χ σ ^ a.val * R r a at hχ
  have hread (σ : Gal(ℂ/K)) : phaseOf r σ.toRingEquiv = χ σ ^ (1 : ZMod m).val := by
    change σ (R r (cyc m σ.toRingEquiv)⁻¹.val) / R r 1 = _
    rw [(hχ σ).1, Units.mul_inv, mul_div_cancel_right₀ _ (circularR_ne_zero hr 1)]
  refine ⟨⟨χ ^ (1 : ZMod m).val, fun σ => by rw [MonoidHom.pow_apply, hread]⟩, fun σ => ?_⟩
  have hp (a : ZMod m) : phaseOf r σ.toRingEquiv ^ a.val = χ σ ^ a.val := by
    rw [hread, ← pow_mul]
    by_cases hm : 1 < m
    · rw [(ZMod.val_eq_one hm 1).mpr rfl, one_mul]
    · have ha : a.val = 0 := by have := a.val_lt; omega
      rw [ha, mul_zero]
  simp only [hp]
  exact hχ σ

/-- Ordinary character on automorphisms over the ground field. -/
def phaseOfHom (hr : ∀ v, r v ≠ 0)
    (heq : ∀ (σ : Gal(ℂ/K)) v, σ (r v ^ m) = r (cyc m σ.toRingEquiv * v) ^ m) :
    Gal(ℂ/K) →* ℂ :=
  (phaseOf_descent K hr heq).1.choose.copy (fun σ => phaseOf r σ.toRingEquiv)
    (funext (phaseOf_descent K hr heq).1.choose_spec)

@[simp] theorem phaseOfHom_apply (hr : ∀ v, r v ≠ 0)
    (heq : ∀ (σ : Gal(ℂ/K)) v, σ (r v ^ m) = r (cyc m σ.toRingEquiv * v) ^ m)
    (σ : Gal(ℂ/K)) : phaseOfHom K hr heq σ = phaseOf r σ.toRingEquiv := rfl

end Circular
end TorsionFields
