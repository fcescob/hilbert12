import Universal.Prime.Masses
import Universal.Artin
import SignedRay.Decomposition

noncomputable section
namespace TorsionFields.PrimeEstimate
open NumberField IsDedekindDomain Hilbert12
open scoped Classical

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    (Y : IntermediateField K ℂ) [FiniteDimensional K Y] [IsAbelianGalois K Y] [NumberField Y]

/-- At a prime with trivial arithmetic Frobenius, every lift has the same norm,
and there are exactly `[Y : K]` of them. This counts all powers at once. -/
private lemma split_fiber (B : ℝ) (v : Place K) (h : IsArithmeticFrobenius Y v.asIdeal 1) :
    (∑' w : (fun w : Place Y => w.under (𝓞 K)) ⁻¹' {v}, perPlace B w.val) =
      (Module.finrank K Y : ℝ) * perPlace B v := by
  have hef (Q : Ideal (𝓞 Y)) [hQ : Q.IsPrime] [Q.LiesOver v.asIdeal] :
      Q.ramificationIdx (𝓞 K) = 1 ∧ Q.inertiaDeg (𝓞 K) = 1 := by
    obtain ⟨he,hf⟩ := h Q hQ (Ideal.over_def Q v.asIdeal).symm
    have hσ : SignedRay.Frob.At v Q (1 : Gal(Y/K)) := hf
    exact ⟨he, Nat.eq_one_of_dvd_one (by simpa only [orderOf_one] using hσ.inertiaDeg_dvd)⟩
  let S := (fun w : Place Y => w.under (𝓞 K)) ⁻¹' {v}
  have hb : Set.BijOn HeightOneSpectrum.asIdeal S (v.asIdeal.primesOver (𝓞 Y)) := by
    refine ⟨?_, fun _ _ _ _ he => HeightOneSpectrum.ext_iff.mpr he, ?_⟩
    · intro w hw
      change w.under (𝓞 K) = v at hw
      exact ⟨w.isPrime, ⟨(congrArg HeightOneSpectrum.asIdeal hw).symm⟩⟩
    · intro Q hQ
      let _ : Q.LiesOver v.asIdeal := hQ.2
      refine ⟨⟨Q,hQ.1,Ideal.ne_bot_of_mem_primesOver v.ne_bot hQ⟩, ?_, rfl⟩
      exact HeightOneSpectrum.ext_iff.mpr (Ideal.over_def Q v.asIdeal).symm
  have hc : S.ncard = Module.finrank K Y := by
    let _ : IsGaloisGroup Gal(Y/K) (𝓞 K) (𝓞 Y) :=
      IsGaloisGroup.of_isFractionRing Gal(Y/K) (𝓞 K) (𝓞 Y) K Y
    obtain ⟨Q⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 Y)))
    obtain ⟨he,hf⟩ := hef Q.val
    have hd := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
      v.asIdeal (𝓞 Y) Gal(Y/K)
    rw [Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal Q.val Gal(Y/K),
      Ideal.inertiaDegIn_eq_inertiaDeg v.asIdeal Q.val Gal(Y/K), he, hf, mul_one, mul_one,
      IsGalois.card_aut_eq_finrank] at hd
    exact hb.ncard_eq.trans hd
  calc
    _ = ∑' _ : S, perPlace B v := by
      refine tsum_congr fun w => ?_
      let _ : w.val.asIdeal.LiesOver v.asIdeal := (hb.mapsTo w.property).2
      unfold perPlace
      rw [← Ideal.absNorm_pow_inertiaDeg v.asIdeal w.val.asIdeal, (hef w.val.asIdeal).2, pow_one]
    _ = _ := by rw [tsum_const, Nat.card_coe_set_eq, hc, nsmul_eq_mul]

/-- Completely split prime-norm places away from the modulus contribute their
full degree multiple to the sum upstairs. -/
theorem ordinary_le_of_split (m : Modulus K) {B : ℝ} (hB : 1 ≤ B)
    (hsplit : ∀ P : PrimeTo m, P.val.IsPrime → P.val.absNorm.Prime →
      (P.val.absNorm : ℝ) ≤ B^2 → IsArithmeticFrobenius Y P.val 1) :
    (Module.finrank K Y : ℝ) * ordinary B m.finite ≤ ∑' w : Place Y, perPlace B w := by
  have hpos := zero_lt_one.trans_le hB
  have hu := (summable_of_hasFiniteSupport (perPlace_finite (K := Y) hpos)).hasSum.tsum_fiberwise
    (fun w : Place Y => w.under (𝓞 K))
  have hd : Summable _ := summable_of_hasFiniteSupport (selected_finite hpos
    (fun v : Place K => v.asIdeal.absNorm.Prime ∧ ¬ m.finite ≤ v.asIdeal))
  refine hasSum_le ?_ (hd.hasSum.mul_left (Module.finrank K Y : ℝ)) hu
  intro v
  have hn : 0 ≤ ∑' w : (fun w : Place Y => w.under (𝓞 K)) ⁻¹' {v}, perPlace B w.val :=
    tsum_nonneg fun _ => perPlace_nonneg hpos _
  by_cases hv : v.asIdeal.absNorm.Prime ∧ ¬ m.finite ≤ v.asIdeal
  · rw [ite_eq_left hv]
    by_cases hsize : (v.asIdeal.absNorm : ℝ) ≤ B^2
    · have hcop : v.asIdeal ⊔ m.finite = ⊤ :=
        v.isMaximal.out.2 _ ⟨le_sup_left, fun h => hv.2 (le_sup_right.trans h)⟩
      exact (split_fiber Y B v (hsplit ⟨v.asIdeal,v.ne_bot,hcop⟩ v.isPrime hv.1 hsize)).symm.le
    · rw [perPlace_zero hpos (lt_of_not_ge hsize), mul_zero]
      exact hn
  · rw [ite_eq_right hv, mul_zero]
    exact hn

end TorsionFields.PrimeEstimate
