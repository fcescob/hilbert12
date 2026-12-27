import Universal.Tower

noncomputable section
namespace TorsionFields
open Finset
open scoped Classical

variable {K : Type} [Field K] [Algebra K ℂ] (x : K) (hx : ‖algebraMap K ℂ x‖ < 1)

include hx

/-- The bound on a block survives every conjugation, by the word expansion. -/
theorem bounded_map_B (n : ℕ) (σ : Gal(ℂ/K)) :
    Hilbert12.TorsionSeparation.Bounded (fun k => σ (B k (algebraMap K ℂ x) 1)) n := by
  intro k hk _
  simp only [B_orbit x hx]
  refine (norm_sum_le _ _).trans (le_trans ?_ (weight_sum hk hx))
  exact sum_le_sum fun u _ => by rw [norm_mul, norm_mode x hx, mul_one]

/-- Write a conjugate in the real chord-weight normalization of the separation lemma. -/
theorem map_F_separation {n : ℕ} [NeZero n] {q : ℂ} (hq : q ^ n = 1) (σ : Gal(ℂ/K)) :
    σ (F (algebraMap K ℂ x) q) = Hilbert12.TorsionSeparation.F d n (σ q)
      (fun k => σ (B k (algebraMap K ℂ x) 1)) := by
  have hu : ‖σ q‖ = 1 := Complex.norm_eq_one_of_pow_eq_one
    (show (σ q) ^ n = 1 by rw [← map_pow, hq, map_one]) (NeZero.ne _)
  have he : Ico 2 (n + 1) = Icc 2 n := Ico_succ_right_eq_Icc _ _
  rw [Hilbert12.TorsionSeparation.F, ← add_assoc, Hilbert12.TorsionSeparation.tail,
    he, ← sum_coe_sort, F_orbit x hx (NeZero.pos n) hq]
  simp only [W_unit hu, Complex.real_smul, Complex.ofReal_mul, B_orbit x hx]

/-- A conjugate cannot move the principal argument while fixing its value. -/
theorem fix_principal_of_fix_F (n : ℕ) [NeZero n] (σ : Gal(ℂ/K))
    (h : σ (F (algebraMap K ℂ x) (principal n)) = F (algebraMap K ℂ x) (principal n)) :
    σ (principal n) = principal n := by
  have hp := (principal_primitive n).pow_eq_one
  exact (Hilbert12.principal_argument (NeZero.pos n) (q' := σ (principal n))
    (by rw [← map_pow, hp, map_one]) (bounded_map_B x hx n 1) (bounded_map_B x hx n σ)
    ((map_F_separation x hx hp 1).symm.trans (h.symm.trans (map_F_separation x hx hp σ)))).symm

end TorsionFields
