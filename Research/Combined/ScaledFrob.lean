import Research.Combined.PrimeKernel
import Research.Combined.FrobRatio
import Research.Combined.WeberReduction
import Research.Combined.AbsoluteActionUnits

noncomputable section
namespace TorsionFields.Combined
open Hilbert12 Hilbert12.CM NumberField IsLocalRing

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    {I : Fractional K} {s : ℂ} {L : PeriodPair}

/-- At every sufficiently large prime of prime norm, division of the ideal by that
prime induces Frobenius on the singular modulus and, away from the target lattice,
on all three Weber branches. The bound is uniform in the valuation and target basis. -/
theorem scaled_frobenius (hK : ImaginaryQuadratic K) (hI : I ≠ 0) (hs : s ≠ 0)
    (hL : IdealPeriods I s L) (h₂ : IsAlgebraic ℚ L.g₂) (h₃ : IsAlgebraic ℚ L.g₃)
    (z : ℂ) (hz : IsAlgebraic ℚ (L.weierstrassP z)) :
    ∃ N : ℕ, ∀ (P : Ideal (𝓞 K)) (M : PeriodPair) (V : ValuationSubring ℂ),
      P.absNorm.Prime → N < P.absNorm → IdealPeriods (I / (P : Fractional K)) s M →
      Centered V P → V.valuation (jInvariant M - jInvariant L ^ P.absNorm) < 1 ∧
        (z ∉ M.lattice → ∀ i : Fin 3,
          V.valuation (weberBranches M z i - weberBranches L z i ^ P.absNorm) < 1) := by
  obtain ⟨N, S, hS, hker⟩ := prime_kernel hK hI hs hL h₂ h₃
  have h27 : IsAlgebraic ℚ (27 : ℂ) := by
    simpa only [Nat.cast_ofNat] using (isAlgebraic_natCast 27 : IsAlgebraic ℚ ((27 : ℕ) : ℂ))
  have hΔ : IsAlgebraic ℚ (latticeDiscriminant L) := (h₂.pow 3).sub (h27.mul (h₃.pow 2))
  obtain ⟨D, hD⟩ := valuation_eq_one_of_large_prime _ hΔ (latticeDiscriminant_ne_zero L)
  let den := fun x : ℂ => Algebra.natDenominator x
  refine ⟨max (max N (S.sup den)) (max (max 3 D)
    (max (max (den L.g₂) (den L.g₃)) (den (L.weierstrassP z)))), ?_⟩
  intro P M V hp hlarge hM hV
  simp only [max_lt_iff] at hlarge
  obtain ⟨⟨hn, hsup⟩, ⟨hp3, hd⟩, ⟨hd₂, hd₃⟩, hdz⟩ := hlarge
  have hvp : V.valuation (P.absNorm : ℂ) < 1 := by simpa using (hV _).mpr P.absNorm_mem
  let : Fact P.absNorm.Prime := ⟨hp⟩
  let : CharP (ResidueField V) P.absNorm := by
    apply (CharP.charP_iff_prime_eq_zero hp).mpr
    rw [← map_natCast (residue V) P.absNorm, residue_eq_zero_iff, V.valuation_lt_one_iff]
    simpa using hvp
  have integral {x : ℂ} (hx : IsAlgebraic ℚ x) (hb : den x < P.absNorm) :=
    valuation_le_one_of_denominator_lt hx hp hb V hvp
  have good : GoodCurve V L := by
    refine ⟨integral h₂ hd₂, integral h₃ hd₃, hD _ hp hd V hvp, ?_, ?_⟩
    · simpa only [Nat.cast_ofNat] using
        valuation_natCast_eq_one_of_lt (n := 2) hp (by decide) (by omega) V hvp
    · simpa only [Nat.cast_ofNat] using valuation_natCast_eq_one_of_lt hp (by decide) hp3 V hvp
  have hbig := hker P M V hp hn hM hV good fun x hx =>
    integral (hS x hx) ((Finset.le_sup (f := den) hx).trans_lt hsup)
  obtain ⟨t, ht⟩ := prime_reps hI hs hp hL hM
  obtain ⟨a, b, c, fr⟩ := exists_frame L
  have fs : Frame M a b c := by
    apply fr.lift ht.le
    intro u hu h2
    have hpu := prime_killed (mt Ideal.absNorm_eq_zero_iff.mpr hp.ne_zero) hL hM hu
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
    rw [show u = (P.absNorm : ℂ) * u - k • (2 * u) by rw [hk, nsmul_eq_mul]; push_cast; ring]
    exact L.lattice.sub_mem hpu (L.lattice.nsmul_mem h2 k)
  obtain ⟨d, hd0, e₂, e₃, ex⟩ := ht.frobRatio good
    (fun i hi => hbig _ (ht.mem i) (ht.off hi)) fr fs
    (good.half_integral fr.ha) (good.half_integral fr.hb) (good.half_integral fr.hc)
  refine ⟨good.jInvariant_frobenius hd0 e₂ e₃, fun hoff => ?_⟩
  have hx := integral hz hdz
  exact good.weberBranches_frobenius hd0 e₂ e₃ z hx (ex z hoff hx)

end TorsionFields.Combined
