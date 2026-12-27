import Universal.LargeSpectrumBounds
import Universal.MixedSpectrum

noncomputable section
open Finset Complex
open scoped Classical
namespace TorsionFields
open Hilbert12.TorsionSeparation (factorialCoeff_decay)

variable {K : Type} [Field K] [Algebra K ℂ] {x : K}
  {L : IntermediateField K ℂ} [Normal K L] {n J D : ℕ} [NeZero n]
  {R : Type} [CommGroup R]

private lemma l_sum {α : Type} [Fintype α] (f : α → ℂ) :
    l (∑ a, f a) = ∑ a, l (f a) := by simp [l, sum_add_distrib]

private lemma l_add (z w : ℂ) : l (z + w) = l z + l w := by
  simp only [l, add_re, add_im]
  ring

private lemma l_le_twice (z : ℂ) : l z ≤ 2 * ‖z‖ := by
  rw [two_mul]
  exact add_le_add ((le_abs_self _).trans (abs_re_le_norm z))
    ((le_abs_self _).trans (abs_im_le_norm z))

private lemma twist_eq_one (ψ χ : R →* ℂ) :
    ψ * χ.comp invMonoidHom = 1 ↔ ψ = χ := by
  constructor
  · intro h
    apply MonoidHom.ext
    intro g
    have hg : ψ g * χ g⁻¹ = 1 := DFunLike.congr_fun h g
    calc
      ψ g = ψ g * (χ g⁻¹ * χ g) := by rw [← map_mul, inv_mul_cancel, map_one, mul_one]
      _ = χ g := by rw [← mul_assoc, hg, one_mul]
  · rintro rfl
    apply MonoidHom.ext
    intro g
    change ψ g * ψ g⁻¹ = 1
    rw [← map_mul, mul_inv_cancel, map_one]

namespace Model
variable (M : Model x L n R) [Fintype R]

/-- The diagonal Laurent frequencies, keeping exactly the levels used in `eval`. -/
def constantTerm (χ : R →* ℂ) : ℂ :=
  (if χ = 1 then 2 else 0) + ∑ k : Levels n, ∑ a : Word k.val,
    (d k.val : ℂ) * weight (algebraMap K ℂ x) a *
      (if M.modeAt k a = χ then (Wct k.val : ℂ) else 0)

private lemma l_diagonal (χ : R →* ℂ) (k : Levels n) (a : Word k.val) :
    l ((d k.val : ℂ) * weight (algebraMap K ℂ x) a *
      (if M.modeAt k a = χ then (Wct k.val : ℂ) else 0)) =
    if M.modeAt k a = χ then d k.val * l (weight (algebraMap K ℂ x) a) * Wct k.val else 0 := by
  split <;> simp [l, mul_add, add_mul]

theorem constantTerm_lower (hx : ‖algebraMap K ℂ x‖ < 1)
    (hJ : 2 ≤ J) (hJn : J ≤ n) (hcov : Covered x L J) (χ : Gal(L/K) →* ℂ) :
    margin J ≤ l (M.constantTerm (χ.comp M.res)) := by
  obtain ⟨a, ha⟩ := hcov χ
  let j : Levels n := ⟨J, mem_Icc.mpr ⟨hJ, hJn⟩⟩
  have he : M.modeAt j a = χ.comp M.res := by
    apply MonoidHom.ext
    intro g
    obtain ⟨σ, rfl⟩ := M.onto g
    rw [M.mode_read, MonoidHom.comp_apply, M.res_read]
    exact (ha σ).symm
  let b (k : Levels n) (u : Word k.val) :=
    if M.modeAt k u = χ.comp M.res then d k.val * l (weight (algebraMap K ℂ x) u) * Wct k.val
    else 0
  have hb (k : Levels n) (u : Word k.val) : 0 ≤ b k u := by
    have hk := (mem_Icc.mp k.property).1
    have hd : 0 < d k.val := factorialCoeff_decay.pos _ hk
    have hw := weight_pos hk hx u
    unfold b
    split <;> positivity
  simp only [constantTerm, l_add, l_sum, l_diagonal]
  refine le_add_of_nonneg_of_le ?_ ?_
  · split <;> norm_num [l]
  calc
    margin J = d J * (1 / (2 * ((J : ℝ) * Fintype.card (Block J)) ^ J)) * 1 := by
      rw [margin, mul_one, mul_one_div]
    _ ≤ b j a := by
      have hd : 0 < d J := factorialCoeff_decay.pos _ hJ
      unfold b
      rw [ite_eq_left he]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (weight_lower hJ hx a) hd.le)
        (Wct_real_bounds J).1 zero_le_one (mul_nonneg hd.le (weight_pos hJ hx a).le)
    _ ≤ ∑ u, b j u := single_le_sum (fun u _ => hb j u) (mem_univ a)
    _ ≤ ∑ k, ∑ u, b k u := single_le_sum (f := fun k => ∑ u, b k u)
      (fun k _ => sum_nonneg (fun u _ => hb k u)) (mem_univ j)

private def moving (u : (ZMod n)ˣ) (χ : R →* ℂ) (k : Levels n) (a : Word k.val) :=
  (∑ g, (M.modeAt k a * χ.comp invMonoidHom) g *
    W (principal n ^ (M.power g * u).val.val) k.val) / (Fintype.card R : ℂ)

private def linear (u : (ZMod n)ˣ) (χ : R →* ℂ) :=
  (∑ g, χ g⁻¹ * principal n ^ (M.power g * u).val.val) / (Fintype.card R : ℂ)

private lemma coeff_expansion (u : (ZMod n)ˣ) (χ : R →* ℂ) :
    coeff (M.eval u) χ = (if χ = 1 then 2 else 0) + M.linear u χ +
      ∑ k : Levels n, ∑ a : Word k.val,
        (d k.val : ℂ) * weight (algebraMap K ℂ x) a * M.moving u χ k a := by
  let ν := χ.comp invMonoidHom
  let q (g : R) := principal n ^ (M.power g * u).val.val
  have h (g : R) : M.eval u g * χ g⁻¹ = 2 * ν g + χ g⁻¹ * q g +
      ∑ k : Levels n, ∑ a : Word k.val, (d k.val : ℂ) * weight (algebraMap K ℂ x) a *
        ((M.modeAt k a * ν) g * W (q g) k.val) := by
    dsimp only [eval, ν, q, MonoidHom.mul_apply, MonoidHom.comp_apply, invMonoidHom_apply]
    rw [add_mul, add_mul, sum_mul, mul_comm (principal n ^ _) (χ g⁻¹)]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [mul_sum, sum_mul]
    exact sum_congr rfl fun a _ => by ring
  have hν : ν = 1 ↔ χ = 1 := by
    simpa only [one_mul, eq_comm (a := (1 : R →* ℂ)) (b := χ)] using twist_eq_one 1 χ
  unfold coeff
  simp_rw [h]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, add_div, add_div, mul_div_assoc,
    mixed_mean_character]
  simp only [hν, mul_ite, mul_one, mul_zero]
  congr 1
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun a _ => ?_
  rw [← mul_sum, mul_div_assoc]
  rfl

private lemma level_error (hx : ‖algebraMap K ℂ x‖ < 1) (hi : M.power.range.index ≤ D)
    (u : (ZMod n)ˣ) (χ : R →* ℂ) (k : Levels n) :
    ‖(∑ a : Word k.val, (d k.val : ℂ) * weight (algebraMap K ℂ x) a * M.moving u χ k a) -
      (∑ a : Word k.val, (d k.val : ℂ) * weight (algebraMap K ℂ x) a *
        (if M.modeAt k a = χ then (Wct k.val : ℂ) else 0))‖ ≤
      (D : ℝ) * Real.sqrt n / n.totient * (3 * d k.val * k.val * 4 ^ (k.val - 1)) := by
  let E := (D : ℝ) * Real.sqrt n / n.totient
  have hk := (mem_Icc.mp k.property).1
  have hd : 0 < d k.val := factorialCoeff_decay.pos _ hk
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ a : Word k.val, d k.val * ‖weight (algebraMap K ℂ x) a‖ *
        (E * k.val * 4 ^ (k.val - 1)) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
      rw [← mul_sub, norm_mul, norm_mul, norm_real, Real.norm_of_nonneg hd.le]
      have ht := mixed_W M.power hi u (M.modeAt k a * χ.comp invMonoidHom) k.val
      simp only [twist_eq_one] at ht
      exact mul_le_mul_of_nonneg_left ht (by positivity)
    _ ≤ d k.val * 3 * (E * k.val * 4 ^ (k.val - 1)) := by
      rw [← sum_mul, ← mul_sum]
      have hE : 0 ≤ E := by unfold E; positivity
      gcongr
      exact weight_sum hk hx
    _ = _ := by unfold E; ring

/-- The finite mixed Fourier estimate, before replacing the sum by its uniform bound. -/
theorem coeff_error_le (hx : ‖algebraMap K ℂ x‖ < 1) (hi : M.power.range.index ≤ D)
    (u : (ZMod n)ˣ) (χ : R →* ℂ) :
    ‖coeff (M.eval u) χ - M.constantTerm χ‖ ≤ (D : ℝ) * Real.sqrt n / n.totient *
      (1 + ∑ k : Levels n, 3 * d k.val * k.val * 4 ^ (k.val - 1)) := by
  rw [M.coeff_expansion, constantTerm, add_assoc, add_sub_add_left_eq_sub,
    add_sub_assoc, ← sum_sub_distrib, mul_add, mul_one, mul_sum]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact mixed_gauss_linear M.power hi u (χ.comp invMonoidHom)
  · exact (norm_sum_le _ _).trans (sum_le_sum fun k _ => M.level_error hx hi u χ k)

theorem coeff_error_lt (hx : ‖algebraMap K ℂ x‖ < 1) (hn : 2 ≤ n)
    (hD : 0 < D) (hi : M.power.range.index ≤ D) (u : (ZMod n)ˣ) (χ : R →* ℂ) :
    ‖coeff (M.eval u) χ - M.constantTerm χ‖ < 2 * ((D : ℝ) * Real.sqrt n / n.totient) := by
  refine (M.coeff_error_le hx hi u χ).trans_lt ?_
  rw [mul_comm (2 : ℝ)]
  have hp := Nat.totient_pos.mpr (NeZero.pos n)
  exact mul_lt_mul_of_pos_left (by linarith only [mixed_cost_le hn]) (by positivity)

/-- Every target character has positive resolvent at every primitive argument beyond
   the explicit threshold, provided all characters already occur at level `J`. -/
theorem large_coeff_pos (hx : ‖algebraMap K ℂ x‖ < 1)
    (hJ : 2 ≤ J) (hJn : J ≤ n) (hcov : Covered x L J) (hD : 0 < D)
    (hi : M.power.range.index ≤ D) (hn : (12 * (D : ℝ) / margin J) ^ 4 < n)
    (u : (ZMod n)ˣ) (χ : Gal(L/K) →* ℂ) :
    0 < l (coeff (M.eval u) (χ.comp M.res)) := by
  have he := l_le_twice (M.constantTerm (χ.comp M.res) - coeff (M.eval u) (χ.comp M.res))
  rw [norm_sub_rev, show ∀ z w : ℂ, l (z - w) = l z - l w by
    intro z w; simp only [l, sub_re, sub_im]; ring] at he
  linarith only [he, M.constantTerm_lower hx hJ hJn hcov χ,
    M.coeff_error_lt hx (hJ.trans hJn) hD hi u (χ.comp M.res), large_order_bound hJ hn]

end Model
end TorsionFields
