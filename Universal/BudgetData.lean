import Universal.Budget
import Universal.CoordinateCoding

noncomputable section
namespace TorsionFields.Budget
open Filter Finset Module
open scoped Classical Topology

variable {K : Type} [Field K] [NumberField K] {x : K}

private lemma real_threshold (x : K) :
    ∃ ρ : ℚ, 1 < ρ ∧ ∀ v : K →+* ℝ, 1 < |v x| → (ρ : ℝ) ≤ |v x| := by
  let s := {v : K →+* ℝ | 1 < |v x|}
  by_cases hs : s.Nonempty
  · obtain ⟨v, hv, hmin⟩ := Set.exists_min_image s (fun w => |w x|) s.toFinite hs
    obtain ⟨ρ, hρ, hρv⟩ := exists_rat_btwn (show 1 < |v x| from hv)
    exact ⟨ρ, by exact_mod_cast hρ, fun w hw => hρv.le.trans (hmin w hw)⟩
  · exact ⟨2, by norm_num, fun v hv => (hs ⟨v, hv⟩).elim⟩

/-- A primitive element supplies all fixed arithmetic inputs to the level test. -/
theorem nonempty_data (hgen : IntermediateField.adjoin ℚ ({x} : Set K) = ⊤) :
    Nonempty (Data x) := by
  have hx : IsAlgebraic ℤ x :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ K).2 (Algebra.IsAlgebraic.isAlgebraic x)
  let D := Algebra.natDenominator x
  let b := fun φ : K →+* ℂ => ⌈‖φ ((D : K) * x)‖⌉₊
  let H := max (max 2 D) (univ.sup b)
  obtain ⟨f, hf, hdeg, hroot⟩ := CoordinateCoding.integral_equation x
  obtain ⟨ρ, hρ, hout⟩ := real_threshold x
  refine ⟨⟨D, H, f, ρ, Nat.pos_of_ne_zero hx.natDenominator_ne_zero,
    (le_max_left 2 D).trans (le_max_left _ _), (le_max_right 2 D).trans (le_max_left _ _),
    ?_, ?_, hgen, hf, hdeg, hroot, hρ, hout⟩⟩
  · simpa only [nsmul_eq_mul] using Algebra.isIntegral_natDenominator_smul x
  · intro φ
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr
      ((Finset.le_sup (f := b) (mem_univ φ)).trans (le_max_right _ _)))

/-- The floor in the dyadic exponent costs at most one power of two
when the cubic term is estimated at the next integer. -/
private lemma cubic_dyadic {r : ℕ} (hr : 0 < r) :
    Tendsto (fun J : ℕ => (J : ℝ)^3 / 2^(3*J/r)) atTop (𝓝 0) := by
  let n := fun J : ℕ => 3*J/r + 1
  have hn : Tendsto n atTop atTop := by
    refine tendsto_atTop_mono ?_ (Nat.tendsto_div_const_atTop hr.ne')
    intro J
    exact (Nat.div_le_div_right (by omega : J ≤ 3*J)).trans (Nat.le_succ _)
  have h := ((tendsto_pow_const_div_const_pow_of_one_lt 3 (by norm_num : (1:ℝ) < 2)).comp
    hn).const_mul (2 * (r:ℝ)^3)
  rw [mul_zero] at h
  refine squeeze_zero (fun J => by positivity) (fun J => ?_) h
  have hJ : J ≤ r * n J := (show J ≤ 3*J by omega).trans (Nat.lt_mul_div_succ (3*J) hr).le
  calc
    _ ≤ ((r:ℝ) * n J)^3 / 2^(3*J/r) := by gcongr; exact_mod_cast hJ
    _ = 2 * (r:ℝ)^3 * ((n J : ℝ)^3 / 2^(n J)) := by
      rw [show (2:ℝ)^(n J) = 2^(3*J/r) * 2 from pow_succ _ _]
      ring

/-- With the order and tower bound fixed, the three error terms decay faster
than the inverse cubic required by the level test. -/
theorem eventually_fits (A : Data x) {r T : ℕ} (hr : 2 ≤ r) (_hT : 0 < T) :
    ∀ᶠ J in atTop, Fits A r T J := by
  have hρ : 1 < (A.ρ : ℝ) := by exact_mod_cast A.rho
  have h8 : (1 : ℝ) < 8 := by norm_num
  let c := (A.Bstar r T : ℝ) * finrank ℚ K * r * (A.H:ℝ)^(finrank ℚ K-1)
  have hη := (cubic_dyadic (show 0 < r by omega)).const_mul (2 * (r:ℝ) * A.Cstar r * c)
  have hs := (tendsto_pow_const_div_const_pow_of_one_lt 3 hρ).const_mul
    (2 * (A.Cstar r:ℝ) * (A.ρ:ℝ)^(finrank ℚ K) / A.ρ)
  have hf := ((tendsto_pow_const_div_const_pow_of_one_lt 4 h8).add
    (tendsto_pow_const_div_const_pow_of_one_lt 3 h8)).const_mul (A.fmass:ℝ)
  have h := ((hη.add hs).add hf).mul_const 100
  simp only [mul_zero, add_zero, zero_mul] at h
  filter_upwards [eventually_ge_atTop (finrank ℚ K), eventually_ge_atTop r,
    h.eventually (gt_mem_nhds zero_lt_one)] with J hdim horder herr
  have hJ : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  refine ⟨hdim, horder, (le_div_iff₀ (by positivity)).mpr ?_⟩
  refine le_trans (le_of_eq ?_) herr.le
  rw [Data.eta, Data.shift, pow_succ _ (J-finrank ℚ K),
    inv_pow_sub₀ (zero_lt_one.trans hρ).ne' hdim]
  dsimp only [c]
  ring

/-- In particular, a dyadic level passes the same test with the same constants. -/
theorem exists_fits_pow_two (A : Data x) {r T : ℕ} (hr : 2 ≤ r) (hT : 0 < T) :
    ∃ j : ℕ, Fits A r T (2^j) :=
  ((tendsto_pow_atTop_atTop_of_one_lt (by decide : (1 : ℕ) < 2)).eventually
    (eventually_fits A hr hT)).exists

end TorsionFields.Budget
