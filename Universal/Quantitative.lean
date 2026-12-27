import Universal.PrimeData
import Universal.PrimaryIdentity
import Universal.KbarBridge
import Universal.KummerSeed
import Universal.PrimaryProducts
import Universal.Packets
import Universal.BudgetData

/-! Proposition 8.1. From the subgroup of the prescribed modulus to the
literal block budget, with no search over fields or characters in the test. -/
noncomputable section
namespace TorsionFields.Budget
open Module Finset Hilbert12 DivisionFrobenius DivisionFrobenius.Families
open DivisionFrobenius.Primary DivisionFrobenius.RayDecomp
open scoped Classical

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {n p : ℕ} {f : Modulus K}

lemma primary_piece (χ : RayClass f →* ℂˣ) (hχ : ∀ g, χ g ^ (n+1) = 1)
    (hp : p ∈ (len n).primeFactors) (hq : 2 < p ^ (len n).factorization p) :
    PrimaryPiece K (R (n+1)) (towerBound K (R (n+1)) f.finite.absNorm) p
      (fun σ => (primaryComp (len n) p χ (Ray.classOf f σ) : ℂ)) := by
  obtain ⟨W,hw,hW,hl,hf,⟨D⟩⟩ := bounded_primary χ hχ hp hq
  obtain ⟨z,b,hb,hz,hi,ho,hone,he⟩ := primary_sign D hw hW hl
  let d := ordProjDiv hp
  have hy := kbarEigen_of_smallEigen d D.mL D.ψ (primary_eigen D hw hW hl)
  obtain ⟨s,hs⟩ := seed_of_kbar_eigen d hq (prime_slot_le hp) (height_pos f _) _
    (galCharH_pow d D.mL D.ψ D.ψ_pow_apply) hy
  refine ⟨s,z,b,hb,hz,hi,ho,hone,fun σ => ?_⟩
  dsimp only
  rw [primaryIdentity D hw hf σ,Units.val_mul,he,hs]

theorem raw_of_ray (χ : RayClass f →* ℂˣ) (hχ : ∀ g, χ g ^ (n+1) = 1) :
    RawSupply K (R (n+1)) (towerBound K (R (n+1)) f.finite.absNorm)
      (fun σ => (χ (Ray.classOf f σ) : ℂ)) := by
  let S := (len n).primeFactors.filter fun p => 2 < p ^ (len n).factorization p
  have hsub : S ⊆ (len n).primeFactors := filter_subset _ _
  refine rawSupply_of_primaryPieces (two_le_R _) (height_pos f _)
    (card_lt_R_of_subset_primeFactors (Nat.succ_pos n) hsub)
    (fun p σ => (primaryComp (len n) p χ (Ray.classOf f σ) : ℂ)) ?_ ?_
  · intro σ
    have he : ∏ p ∈ S, primaryComp (len n) p χ = χ := by
      refine (prod_subset hsub ?_).trans (prod_primaryComp_len χ hχ)
      intro p hp h
      exact primaryComp_eq_one_of_eq_two χ hχ hp ((ordProj_eq_two_or_lt hp).resolve_right
        (fun hq => h (mem_filter.mpr ⟨hp,hq⟩)))
    have he' := congrArg (fun c : RayClass f →* ℂˣ => (c (Ray.classOf f σ) : ℂ)) he.symm
    simpa only [MonoidHom.finsetProd_apply,Units.coe_prod] using he'
  · intro p hp
    exact primary_piece χ hχ (hsub hp) (mem_filter.mp hp).2

variable {L : IntermediateField K ℂ} [FiniteDimensional K L] [IsAbelianGalois K L]

lemma raw_of_contained (h : L ≤ ray f) (χ : Gal(L/K) →* ℂ) :
    RawSupply K (R (finrank K L)) (towerBound K (R (finrank K L)) f.finite.absNorm)
      (fun σ => χ (σ.restrictNormal L)) := by
  let ψ := χ.toHomUnits.comp (Ray.label h)
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (finrank_pos (R := K) (M := L)).ne'
  rw [Nat.succ_eq_add_one] at hn
  have he (g : RayClass f) : ψ g ^ (n + 1) = 1 := by
    change χ.toHomUnits (Ray.label h g) ^ (n + 1) = _
    rw [← map_pow,← hn,← IsGalois.card_aut_eq_finrank,pow_card_eq_one',map_one]
  have hs := raw_of_ray ψ he
  simp only [ψ,MonoidHom.comp_apply,Ray.label_classOf,MonoidHom.coe_toHomUnits] at hs
  rwa [hn]

variable {x : K} {J : ℕ}

/-- The order and height used for the literal cutoff, with the given modulus
rather than an unknown conductor of the target. -/
def Ready (A : Data x) (m : Modulus K) (h J : ℕ) :=
  Fits A (R h) (towerBound K (R h) m.finite.absNorm) J

/-- All characters occur at **each** level satisfying the displayed test. -/
theorem effective_coverage (A : Data x) (hx : ‖algebraMap K ℂ x‖ < 1)
    (h : L ≤ ray f) (hL : Compatible x L) (hf : Ready A f (finrank K L) J) : Covered x L J := by
  intro χ
  refine occurs_of_raw A hx (two_le_R _) (height_pos f _) hf (raw_of_contained h χ) ?_
  intro v w hv hw σ τ hσ hτ
  apply congrArg χ
  refine AlgEquiv.ext fun z => Subtype.ext ?_
  exact (AlgEquiv.restrictNormal_commutes σ L z).trans
    ((hL v w hv hw σ τ hσ hτ z z.property).trans (AlgEquiv.restrictNormal_commutes τ L z).symm)

#print axioms effective_coverage
end TorsionFields.Budget
