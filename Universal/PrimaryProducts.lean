import Universal.ShortTransfer

noncomputable section
namespace TorsionFields.Budget
open Finset

/-- The primary parts leave room in the budget for a quadratic factor. -/
theorem card_lt_R_of_subset_primeFactors {h : ℕ} (hh : 0 < h) {S : Finset ℕ}
    (hS : S ⊆ (2*h).primeFactors) : S.card < R h := by
  have hsub : S ⊆ range (2*h+1) := fun _ hp =>
    mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd (by positivity)
      (Nat.dvd_of_mem_primeFactors (hS hp))))
  refine lt_of_le_of_lt (card_le_card hsub) ?_
  rw [card_range]
  exact Nat.lt_succ_self _

/-- Assemble the primary transfers, retaining only the dyadic sign correction. -/
theorem rawSupply_of_primaryPieces {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    {r T : ℕ} (hr : 2 ≤ r) (hT : 0 < T) {S : Finset ℕ} (hS : S.card < r)
    {χ : Gal(ℂ/K) → ℂ} (f : ℕ → Gal(ℂ/K) → ℂ) (hχ : ∀ σ, χ σ = ∏ p ∈ S, f p σ)
    (hpieces : ∀ p ∈ S, PrimaryPiece K r T p (f p)) : RawSupply K r T χ := by
  classical
  have H (p : S) := hpieces p.val p.property
  unfold PrimaryPiece at H
  choose s z b hb hz hi hbound hone hphase using H
  have hcorr : IsIntegral ℤ (∏ p, z p) ∧
      ∀ τ : RingAut ℂ, ‖τ (∏ p, z p)‖ ≤ (r:ℝ)*T := by
    by_cases h2 : 2 ∈ S
    · let q : S := ⟨2, h2⟩
      rw [prod_eq_single_of_mem (f := z) q (mem_univ q)
        (fun p _ hp => hone p (fun e => hp (Subtype.ext e)))]
      exact ⟨hi q, hbound q⟩
    · have h1 : ∏ p, z p = 1 :=
        prod_eq_one fun p _ => hone p (fun e => h2 (e ▸ p.property))
      rw [h1]
      refine ⟨isIntegral_one, fun τ => ?_⟩
      rw [map_one, norm_one]
      exact_mod_cast (show 1 ≤ r*T from Nat.mul_pos (by omega) hT)
  let e := Fintype.equivFin ↥S
  refine ⟨Fintype.card ↥S, by rwa [Fintype.card_coe], fun j => s (e.symm j),
    ∏ p, b p, ∏ p, z p, prod_ne_zero_iff.mpr (fun p _ => hb p), ?_,
    hcorr.1, hcorr.2, fun σ => ?_⟩
  · rw [← prod_pow, map_prod]
    exact Fintype.prod_congr _ _ hz
  · calc
      χ σ = ∏ p : S, f p.val σ := by rw [hχ, ← prod_coe_sort]
      _ = ∏ p, phaseOf (s p).root σ.toRingEquiv * (σ (z p) / z p) :=
        Fintype.prod_congr _ _ (fun p => hphase p σ)
      _ = _ := by
        rw [prod_mul_distrib, prod_div_distrib, map_prod, mul_comm]
        exact congrArg (_ * ·) (e.symm.prod_comp (fun p => phaseOf (s p).root σ.toRingEquiv)).symm

end TorsionFields.Budget
