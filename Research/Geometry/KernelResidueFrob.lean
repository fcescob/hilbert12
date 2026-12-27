import Research.Geometry.CMTypeAtPrime
import Research.Geometry.CofiniteComparisonLocal
import Research.Geometry.ConductorPower

noncomputable section
namespace TorsionFields.Geometry
open NumberField Filter HilbertRamification.Dedekind ConductorPower
open scoped Classical Pointwise

/-- The residue field of a rational prime is its prime field: every integral
representative is an integer. -/
theorem norm_eq_residueChar_rat (v : Place ℚ) : norm v = residueChar v := by
  let p := residueChar v
  have : Fact p.Prime := ⟨residueChar_prime v⟩
  let f := ZMod.castHom (dvd_refl p) (𝓞 ℚ ⧸ v.asIdeal)
  have hs : Function.Surjective f := by
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    let n := Rat.ringOfIntegersEquiv a
    have he : (n : 𝓞 ℚ) = a := Rat.ringOfIntegersEquiv.injective (map_intCast _ n)
    exact ⟨n, by rw [map_intCast, ← map_intCast (Ideal.Quotient.mk v.asIdeal), he]⟩
  exact (Nat.card_congr (Equiv.ofBijective f ⟨f.injective, hs⟩).symm).trans
    (Nat.card_eq_fintype_card.trans (ZMod.card p))

variable {K D : Type} [Field K] [NumberField K] [Field D] [NumberField D]

/-- Over an unramified prime, lifting the finite-field Frobenius gives exactly
one traversal of the decomposition group as the exponent runs through the
residue degree. -/
theorem residueFrob_of_unramified [Algebra K D] [IsGalois K D]
    (v : Place K) (W : Place D) (hw : W.asIdeal.LiesOver v.asIdeal)
    (hu : W.asIdeal.ramificationIdx (𝓞 K) = 1) :
    ∃ (h : ℕ) (σ : Gal(D/K)), 0 < h ∧ Nat.card (𝓞 D ⧸ W.asIdeal) = norm v ^ h ∧
      σ ^ h = 1 ∧ (∀ a : 𝓞 D, Ideal.Quotient.mk W.asIdeal (σ • a) =
        Ideal.Quotient.mk W.asIdeal a ^ norm v) ∧
      Set.BijOn (fun i : Fin h => σ ^ i.val) Set.univ {g : Gal(D/K) | g • W.asIdeal = W.asIdeal} := by
  let k := 𝓞 K ⧸ v.asIdeal
  let l := 𝓞 D ⧸ W.asIdeal
  let : Field k := Ideal.Quotient.field _
  let : Field l := Ideal.Quotient.field _
  let : Fintype k := Fintype.ofFinite k
  let h := Module.finrank k l
  let H := MulAction.stabilizer Gal(D/K) W.asIdeal
  have hcard : Nat.card H = h := by
    have he := dedekindTower_decomposition_card_eq_ramificationIdx_mul_inertiaDeg
      v.asIdeal v.ne_bot W.asIdeal Gal(D/K)
    rw [hu, one_mul, Ideal.inertiaDeg_eq_of_isMaximal v.asIdeal] at he
    exact he
  let F := FiniteField.frobeniusAlgEquivOfAlgebraic k l
  let ρ := Ideal.Quotient.stabilizerHom W.asIdeal v.asIdeal Gal(D/K)
  obtain ⟨σ, hσ⟩ := Ideal.Quotient.stabilizerHom_surjective Gal(D/K) v.asIdeal W.asIdeal F
  have hinj : Function.Injective (fun i : Fin h => σ ^ i.val) := by
    intro i j hij
    have he := congrArg ρ hij
    change ρ (σ ^ i.val) = ρ (σ ^ j.val) at he
    rw [map_pow, map_pow, show ρ σ = F from hσ] at he
    exact (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow k l).injective he
  have hbij := hinj.bijective_of_nat_card_le (show Nat.card H ≤ Nat.card (Fin h) by
    rw [hcard, Nat.card_fin])
  refine ⟨h, σ.val, hcard ▸ Nat.card_pos, Module.natCard_eq_pow_finrank, ?_, ?_, ?_⟩
  · have he : σ ^ h = 1 := by rw [← hcard]; exact pow_card_eq_one'
    exact congrArg Subtype.val he
  · intro a
    have he := DFunLike.congr_fun hσ (Ideal.Quotient.mk W.asIdeal a)
    change Ideal.Quotient.mk W.asIdeal (σ.val • a) =
      Ideal.Quotient.mk W.asIdeal a ^ Fintype.card k at he
    exact he.trans (congrArg (Ideal.Quotient.mk W.asIdeal a ^ ·) Nat.card_eq_fintype_card.symm)
  · refine ⟨fun i _ => H.pow_mem σ.property i.val,
      fun _ _ _ _ he => hinj (Subtype.ext he), ?_⟩
    intro g hg
    obtain ⟨i, hi⟩ := hbij.surjective ⟨g, hg⟩
    exact ⟨i, Set.mem_univ _, congrArg Subtype.val hi⟩

/-- The exceptional rational primes can be chosen independently of the
prolongation to the splitting field. -/
theorem eventually_kernelResidueFrob (D : Type) [Field D] [NumberField D] [IsGalois ℚ D] :
    ∀ᶠ v : Place ℚ in cofinite, ∀ W : Place D, finitePlaceBelow (K := ℚ) W = v →
      ∃ (h : ℕ) (σ : Gal(D/ℚ)), 0 < h ∧ Nat.card (𝓞 D ⧸ W.asIdeal) = residueChar v ^ h ∧
        σ ^ h = 1 ∧ (∀ a : 𝓞 D, Ideal.Quotient.mk W.asIdeal (σ • a) =
          Ideal.Quotient.mk W.asIdeal a ^ residueChar v) ∧
        Set.BijOn (fun i : Fin h => σ ^ i.val) Set.univ
          {g : Gal(D/ℚ) | g • W.asIdeal = W.asIdeal} := by
  filter_upwards [eventually_all_above (K := ℚ) (CMModel.eventually_unramified_indices D)] with v hv
  intro W hw
  have hover : W.asIdeal.LiesOver v.asIdeal := by subst v; exact ⟨rfl⟩
  rw [← norm_eq_residueChar_rat v]
  exact residueFrob_of_unramified v W hover (hv W hover)

#print axioms norm_eq_residueChar_rat
#print axioms residueFrob_of_unramified
#print axioms eventually_kernelResidueFrob
end TorsionFields.Geometry
