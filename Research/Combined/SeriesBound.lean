import Universal.Main
import Universal.ExactLevelsOrbit

noncomputable section
namespace TorsionFields.Combined
open Finset
open scoped Classical

private lemma norm_W_le_four_pow {q : ℂ} (hq : ‖q‖ = 1) (k : ℕ) :
    ‖W q k‖ ≤ 4 ^ k := by
  rw [W_unit hq, Complex.norm_real,
    Real.norm_of_nonneg (Hilbert12.TorsionSeparation.W_nonneg _ _), Hilbert12.TorsionSeparation.W]
  calc
    _ ≤ ∏ _j ∈ Ico 1 k, (4 : ℝ) := by
      refine prod_le_prod₀ (fun _ _ => sq_nonneg _) fun j _ => ?_
      have h : ‖1 - q ^ j‖ ≤ 2 := by
        simpa [norm_pow, hq, one_add_one_eq_two] using norm_sub_le (1 : ℂ) (q ^ j)
      exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (by norm_num)
    _ ≤ _ := by
      rw [prod_const, Nat.card_Ico]
      exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)

private lemma summable_d_four_pow : Summable (fun k : ℕ => d k * 4 ^ k) := by
  refine (Real.summable_pow_div_factorial 4).of_nonneg_of_le
    (fun k => by unfold d Hilbert12.TorsionSeparation.factorialCoeff; positivity) (fun k => ?_)
  rw [d, Hilbert12.TorsionSeparation.factorialCoeff, div_mul_eq_mul_div, one_mul]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (Nat.cast_le.mpr (Nat.factorial_le (by nlinarith)))

/-- The order of the torsion point only changes the cutoff in the finite orbit formula. -/
theorem torsion_conjugates_bounded {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    (x : K) (hx : ‖algebraMap K ℂ x‖ < 1) :
    ∃ B : ℝ, ∀ q : ℂ, q ∈ torsion → ∀ σ : Gal(ℂ/K), ‖σ (F (algebraMap K ℂ x) q)‖ ≤ B := by
  refine ⟨3 + ∑' k : ℕ, d k * 4 ^ k * 3, ?_⟩
  rintro q ⟨n, hn, hq⟩ σ
  have hu : ‖σ q‖ = 1 := Complex.norm_eq_one_of_pow_eq_one
    (show (σ q) ^ n = 1 by rw [← map_pow, hq, map_one]) hn.ne'
  rw [F_orbit x hx hn hq]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (by norm_num [hu])) ?_)
  refine (norm_sum_le _ _).trans (le_trans
    (sum_le_sum (g := fun k : Levels n => d k.val * 4 ^ k.val * 3) fun k _ => ?_) ?_)
  · obtain ⟨hl, hh⟩ := mem_Icc.mp k.property
    have hd : 0 < d k.val := Hilbert12.TorsionSeparation.factorialCoeff_decay.pos _ hl
    rw [← B_orbit x hx, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hd.le]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (norm_W_le_four_pow hu _) hd.le)
      (bounded_map_B x hx n σ _ hl hh) (norm_nonneg _) (by positivity)
  · have hs := (summable_d_four_pow.mul_right 3).sum_le_tsum (Icc 2 n)
      (fun k _ => by unfold d Hilbert12.TorsionSeparation.factorialCoeff; positivity)
    rw [← sum_coe_sort] at hs
    exact hs

/-- Restriction and normalized trace preserve a common bound for the full orbit. -/
theorem norm_projected_le {K : Type} [Field K] [Algebra K ℂ]
    (L : IntermediateField K ℂ) [Normal K L] {z : ℂ} {B : ℝ} (hz : IsAlgebraic K z)
    (hb : ∀ σ : Gal(ℂ/K), ‖σ z‖ ≤ B) (g : Gal(L/K)) : ‖projected L z g‖ ≤ B := by
  obtain ⟨ι, _, _, τ, _, he⟩ := tracePoint_average L hz
  obtain ⟨σ, rfl⟩ := complex_restrict_surjective L g
  rw [projected, AlgEquiv.restrictNormalHom_apply, he, Fintype.expect_eq_sum_div_card,
    map_div₀, map_sum, map_natCast, ← Fintype.expect_eq_sum_div_card]
  exact (RCLike.norm_expect_le (K := ℂ)).trans (expect_le univ_nonempty fun i _ => hb (σ * τ i))

theorem torsion_projected_bounded {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    (x : K) (hx : ‖algebraMap K ℂ x‖ < 1) :
    ∃ B : ℝ, ∀ (m : Hilbert12.Modulus K) (C : Hilbert12.ClassFieldTheory K),
      ∀ q : ℂ, q ∈ torsion → ∀ g : Gal(C.rayField m/K),
        ‖projected (C.rayField m) (F (algebraMap K ℂ x) q) g‖ ≤ B := by
  obtain ⟨B, hb⟩ := torsion_conjugates_bounded x hx
  refine ⟨B, fun m C q hq g => ?_⟩
  have : IsGalois K (C.rayField m) := (C.finiteAbelian m).2.1
  exact norm_projected_le (C.rayField m) (isAlgebraic_F x hx hq) (hb q hq) g

end TorsionFields.Combined
