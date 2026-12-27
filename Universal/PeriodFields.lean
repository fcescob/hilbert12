import Universal.PhaseFields

noncomputable section
namespace TorsionFields.Ground
open IntermediateField

variable {K : Type} [Field K] [Algebra K ℂ] (x : K) (hx : ‖algebraMap K ℂ x‖ < 1)
  {k : ℕ} (p : Block k)
include hx

theorem radical_finite : FiniteDimensional K (radicalField x p) := by
  let S := insert (principal p.m) (Set.range (p.root (algebraMap K ℂ x) 1))
  have : Finite S := ((Set.finite_range _).insert _).to_subtype
  apply finiteDimensional_adjoin (S := S)
  rintro _ (rfl | ⟨v, rfl⟩)
  · apply IsIntegral.of_pow (NeZero.pos p.m)
    rw [(principal_primitive p.m).pow_eq_one]
    exact isIntegral_one
  · exact p.root_isIntegral x hx v

/-- Conjugation permutes the radicals up to powers of the chosen primitive root. -/
private lemma radical_stable (σ : Gal(ℂ/K)) :
    radicalField x p ≤ (radicalField x p).comap σ.toAlgHom := by
  let E := radicalField x p
  have h := holds_radical x p
  refine adjoin_le_iff.mpr ?_
  rintro _ (rfl | ⟨v, rfl⟩)
  · change σ.toRingEquiv (principal p.m) ∈ E
    rw [cyc_spec _ (principal_primitive p.m).pow_eq_one]
    exact pow_mem h.1 _
  · let r := p.root (algebraMap K ℂ x) 1
    let w := cyc p.m σ.toRingEquiv * v
    have hw : r w ≠ 0 := p.root_ne_zero _ _ _
    have he : (σ (r v) / r w) ^ p.m = 1 := by
      rw [div_pow, ← map_pow, p.map_root_pow x hx σ v]
      exact div_self (pow_ne_zero _ hw)
    obtain ⟨j, _, hj⟩ := (principal_primitive p.m).eq_pow_of_pow_eq_one he
    change σ (r v) ∈ E
    rw [(div_eq_iff hw).mp hj.symm]
    exact E.mul_mem (pow_mem h.1 j) (h.2 w)

theorem radical_galois : IsGalois K (radicalField x p) := by
  let E := radicalField x p
  have : FiniteDimensional K E := radical_finite x hx p
  have he : normalClosure K E ℂ = E := by
    refine le_antisymm (normalClosure_le_iff.mpr ?_) E.le_normalClosure
    intro f
    obtain ⟨σ, hσ⟩ := exists_complex_aut_between E.val f
    rintro _ ⟨a, rfl⟩
    change f a ∈ E
    rw [← hσ a]
    exact radical_stable x hx p σ a.property
  have : Normal K E := by
    have hn : IsNormalClosure K E (normalClosure K E ℂ) :=
      Algebra.IsAlgebraic.isNormalClosure_normalClosure (fun _ => IsAlgClosed.splits _)
    exact he ▸ hn.normal
  have : CharZero K := (algebraMap K ℂ).charZero
  exact ⟨⟩

theorem period_finite : FiniteDimensional K (periodField x p) := by
  have := radical_finite x hx p
  let i := inclusion (period_le_radical x p)
  exact FiniteDimensional.of_injective i.toLinearMap i.injective

/-- The period field detects exactly the two arithmetic coordinates, without
requiring the individual radicals to be fixed. -/
theorem fixed_period_iff (σ : Gal(ℂ/K)) :
    (∀ z ∈ periodField x p, σ z = z) ↔
      cyc p.m σ.toRingEquiv = 1 ∧ p.phase (algebraMap K ℂ x) σ.toRingEquiv = 1 := by
  constructor
  · intro hσ
    have hc := cyc_eq_one_of_fixed σ.toRingEquiv (hσ _ (zeta_mem_period x p))
    refine ⟨hc, ?_⟩
    change σ (p.R (algebraMap K ℂ x) 1 (cyc p.m σ.toRingEquiv)⁻¹.val) /
      p.R (algebraMap K ℂ x) 1 1 = 1
    rw [hc, inv_one, Units.val_one, hσ _ (R_mem_period x p 1)]
    exact div_self (circularR_ne_zero (p.root_ne_zero _ 1) 1)
  · rintro ⟨hc, hp⟩
    refine equal_on_adjoin (σ := σ) (τ := 1) ?_
    rintro _ (rfl | ⟨a, rfl⟩)
    · change σ.toRingEquiv (principal p.m) = principal p.m
      rw [cyc_spec _ (principal_primitive p.m).pow_eq_one, hc, ← map_one (cyc p.m),
        ← cyc_spec (1 : RingAut ℂ) (principal_primitive p.m).pow_eq_one]
      rfl
    · rw [p.map_R x hx, hc, hp, Units.val_one, one_mul, one_pow, one_mul]
      rfl

/-- The quotient of the two composites has trivial cyclotomic and phase
coordinates, so they agree on the entire period field. -/
theorem period_abelian : IsAbelianGalois K (periodField x p) := by
  have := period_finite x hx p
  apply isAbelianGalois_of_complex_commute
  intro z hz σ τ
  let ρ := ((cyc p.m).comp (lifted K)).prod (shift x hx p)
  have he : ρ (σ * τ) = ρ (τ * σ) := by rw [map_mul, map_mul, mul_comm]
  have h : ρ ((τ * σ)⁻¹ * (σ * τ)) = 1 := by rw [map_mul, map_inv, he, inv_mul_cancel]
  have hf := (fixed_period_iff x hx p ((τ * σ)⁻¹ * (σ * τ))).mpr
    ⟨congrArg Prod.fst h, congrArg (fun a => a.2.val.val) h⟩
  apply (τ * σ).symm.injective
  exact (hf z hz).trans ((τ * σ).symm_apply_apply z).symm

end TorsionFields.Ground
