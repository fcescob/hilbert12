import Universal.ShortTransfer

/-! Small integral eigenvectors for the finite characters in §8. -/

noncomputable section
namespace TorsionFields.Budget
open Module NumberField Finset
open scoped Classical

variable {K : Type} [Field K] [Algebra K ℂ]

/-- A primitive root in the ground field suffices to fix every value of the character. -/
theorem character_fixed_of_primitiveRoot {G : Type*} [Group G] {m : ℕ} [NeZero m]
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) (hK : ζ ∈ Set.range (algebraMap K ℂ))
    (χ : G →* ℂˣ) (hχ : ∀ g, χ g ^ m = 1) (σ : Gal(ℂ/K)) (g : G) :
    σ (χ g : ℂ) = (χ g : ℂ) := by
  obtain ⟨a, rfl⟩ := hK
  have h : (χ g : ℂ) ^ m = 1 := by rw [← Units.val_pow_eq_pow_val, hχ, Units.val_one]
  obtain ⟨i, _, hi⟩ := hζ.eq_pow_of_pow_eq_one h
  rw [← hi, map_pow, σ.commutes]

/-- The order-two case requires no cyclotomic extension. -/
theorem character_fixed_of_sq_eq_one {G : Type*} [Group G]
    (χ : G →* ℂˣ) (hχ : ∀ g, χ g ^ 2 = 1) (σ : Gal(ℂ/K)) (g : G) :
    σ (χ g : ℂ) = (χ g : ℂ) :=
  character_fixed_of_primitiveRoot (IsPrimitiveRoot.neg_one 0 two_ne_zero.symm)
    ⟨-1, by rw [map_neg, map_one]⟩ χ hχ σ g

variable (L : IntermediateField K ℂ) [NumberField L] [FiniteDimensional K L]

/-- Dedekind independence makes the resolvent a nonzero rational linear map,
so at least one member of the prescribed small basis has nonzero image. -/
private theorem exists_basis_resolvent_ne_zero (χ : Gal(L/K) →* ℂˣ)
    (v : Fin (finrank ℚ L) → L) (hv : LinearIndependent ℚ v) :
    ∃ i, ∑ g : Gal(L/K), (χ g : ℂ)⁻¹ * (g (v i) : ℂ) ≠ 0 := by
  let φ : Gal(L/K) → (L →ₐ[ℚ] ℂ) := fun g => (L.val.comp g.toAlgHom).toRingHom.toRatAlgHom
  have hinj : Function.Injective φ := fun _ _ h =>
    AlgEquiv.ext fun x => Subtype.ext (DFunLike.congr_fun h x)
  have hli := (linearIndependent_algHom_toLinearMap ℚ L ℂ).comp φ hinj
  by_contra! h
  apply inv_ne_zero (χ 1).ne_zero
  refine Fintype.linearIndependent_iff.mp hli (fun g => (χ g : ℂ)⁻¹) ?_ 1
  refine (basisOfLinearIndependentOfCardEqFinrank' v hv (Fintype.card_fin _)).ext fun i => ?_
  simp only [coe_basisOfLinearIndependentOfCardEqFinrank', LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply]
  exact h i

/-- The integral resolvent of a small basis element realizes the inflated character.
Its house is bounded using all embeddings, not just automorphisms fixing `K`. -/
theorem smallEigen_of_houseBasis [IsAbelianGalois K L] {r T : ℕ} (hT : 0 < T)
    (hr : finrank K L ≤ r) (hd : (NumberField.discr L).natAbs ≤ T) (hb : HouseBasis L)
    (χ : Gal(L/K) →* ℂˣ) (hfix : ∀ σ : Gal(ℂ/K), ∀ g, σ (χ g : ℂ) = (χ g : ℂ)) :
    SmallEigen K r T (fun σ => (χ (σ.restrictNormal L) : ℂ)) := by
  obtain ⟨v, hv, hint, hhouse⟩ := hb
  obtain ⟨i, hi⟩ := exists_basis_resolvent_ne_zero L χ v hv
  have hpow (g : Gal(L/K)) : (χ g : ℂ) ^ orderOf g = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_orderOf_eq_one, map_one, Units.val_one]
  refine ⟨_, hi, IsIntegral.sum _ fun g _ => ?_, fun τ => ?_, fun σ => ?_⟩
  · refine (IsIntegral.of_pow (orderOf_pos g) ?_).mul
      (map_isIntegral_int (L.val.comp g.toAlgHom) (hint i))
    rw [inv_pow, hpow, inv_one]
    exact isIntegral_one
  · have hs : Real.sqrt |(NumberField.discr L : ℝ)| ≤ T := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [← Int.cast_abs, ← Nat.cast_natAbs]
      have ht : (1 : ℝ) ≤ T := by exact_mod_cast hT
      exact (Nat.cast_le.mpr hd).trans (le_self_pow₀ ht two_ne_zero)
    rw [map_sum]
    refine (norm_sum_le _ _).trans (le_trans (sum_le_sum fun g _ => ?_)
      (show (∑ _ : Gal(L/K), (T : ℝ)) ≤ _ by
        rw [sum_const, nsmul_eq_mul, card_univ, ← Nat.card_eq_fintype_card,
          IsGalois.card_aut_eq_finrank]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr) (Nat.cast_nonneg _)))
    have ht : ‖τ (χ g : ℂ)‖ = 1 := Complex.norm_eq_one_of_pow_eq_one
      (by rw [← map_pow, hpow, map_one]) (orderOf_pos g).ne'
    rw [map_mul, map_inv₀, norm_mul, norm_inv, ht, inv_one, one_mul]
    exact (hhouse i (τ.toRingHom.comp (L.val.comp g.toAlgHom).toRingHom)).trans hs
  · rw [map_sum, mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft (σ.restrictNormal L)) _ _ fun g => ?_
    rw [map_mul, map_inv₀, hfix, Equiv.coe_mulLeft, AlgEquiv.mul_apply,
      AlgEquiv.restrictNormal_apply, map_mul, Units.val_mul, mul_inv,
      ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (χ _).ne_zero, one_mul]

end TorsionFields.Budget
