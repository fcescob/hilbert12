import Universal.Budget
import Universal.CoordinateCoding

noncomputable section
namespace TorsionFields.Budget
open Module NumberField Polynomial Finset CoordinateCoding
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {x : K}

private lemma mass_add_le (P Q : ℂ[X]) : mass (P + Q) ≤ mass P + mass Q := by
  calc
    _ ≤ ∑ i ∈ (P + Q).support, (‖P.coeff i‖ + ‖Q.coeff i‖) := by
      refine sum_le_sum fun i _ => ?_
      rw [coeff_add]
      exact norm_add_le _ _
    _ ≤ _ := by
      rw [sum_add_distrib]
      exact add_le_add (sum_le_mass P _) (sum_le_mass Q _)

private lemma mass_mul_X_pow (P : ℂ[X]) (n : ℕ) : mass (P * X ^ n) = mass P := by
  symm
  unfold mass
  refine sum_bij (fun i _ => i + n) ?_ (fun _ _ _ _ h => Nat.add_right_cancel h) ?_ ?_
  · simp [Polynomial.mem_support_iff]
  · intro j hj
    rw [Polynomial.mem_support_iff, coeff_mul_X_pow'] at hj
    split at hj
    · next hn => exact ⟨j - n, Polynomial.mem_support_iff.mpr hj, Nat.sub_add_cancel hn⟩
    · contradiction
  · simp

/-- Sum over coefficients before estimating the Lagrange factors. In particular,
the number of allowed coefficients does not enter this bound. -/
private lemma scaled_mass (A : Data x) (hmass : lagMass x ≤ (A.Cx : ℝ)) (J : ℕ)
    (v : (K →+* ℂ) → ℂ) {b : ℝ} (hb : 0 ≤ b) (hv : ∀ φ, ‖v φ‖ ≤ b) :
    mass (Lagrange.interpolate univ (fun φ : K →+* ℂ => φ x) (fun φ => (8 : ℂ)^J * v φ)) ≤
      (8 : ℝ)^J * (A.Cx * b) := by
  let L := Lagrange.basis univ (fun φ : K →+* ℂ => φ x)
  let P := ∑ φ, C ((8 : ℂ)^J * v φ) * L φ
  change (∑ i ∈ P.support, ‖P.coeff i‖) ≤ _
  calc
    _ ≤ ∑ i ∈ P.support, ∑ φ, ‖(8 : ℂ)^J * v φ‖ * ‖(L φ).coeff i‖ := by
      refine sum_le_sum fun i _ => ?_
      unfold P
      rw [finsetSum_coeff]
      simpa only [coeff_C_mul, norm_mul] using
        norm_sum_le univ (fun φ => (C ((8 : ℂ)^J * v φ) * L φ).coeff i)
    _ ≤ (8 : ℝ)^J * b * lagMass x := by
      change _ ≤ (8 : ℝ)^J * b * ∑ φ, mass (L φ)
      rw [sum_comm, mul_sum]
      refine sum_le_sum fun φ _ => ?_
      rw [← mul_sum, norm_mul, norm_pow, Complex.norm_ofNat]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hv φ) (by positivity)) (sum_le_mass _ _)
        (sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
    _ ≤ (8 : ℝ)^J * b * A.Cx := mul_le_mul_of_nonneg_left hmass (by positivity)
    _ = _ := by ring

/-- The nonzero correction occurs only where the node is real and outside the
closed unit disk. Divide by the power used to shift the interpolant. -/
private lemma shifted_value (A : Data x) (J : ℕ) (φ : K →+* ℂ) :
    let n := J - finrank ℚ K + 1
    let c := (desired x φ - 1) * ((φ x)⁻¹)^n
    c * (φ x)^n = desired x φ - 1 ∧ ‖c‖ ≤ A.shift J := by
  have hp : 0 < (A.ρ : ℝ) := lt_trans zero_lt_one (by exact_mod_cast A.rho)
  dsimp only [Data.shift, desired]
  split_ifs with h
  · have hr := ComplexEmbedding.isReal_iff.mpr h.1
    have hl : |hr.embedding x| = ‖φ x‖ := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real, hr.coe_embedding_apply]
    have hx : (A.ρ : ℝ) ≤ ‖φ x‖ := by
      rw [← hl]
      exact A.outside _ (hl.symm ▸ h.2)
    have hn : φ x ≠ 0 := norm_ne_zero_iff.mp (hp.trans_le hx).ne'
    constructor
    · rw [mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hn), mul_one]
    · rw [norm_mul, zero_sub, norm_neg, norm_one, one_mul, norm_pow, norm_inv]
      exact pow_le_pow_left₀ (by positivity) (inv_anti₀ hp hx) _
  · simp only [sub_self, zero_mul, norm_zero, true_and]
    positivity

private lemma sum_coeff_le (J : ℕ) (P : ℤ[X]) (B : ℂ[X]) {e : ℝ}
    (h : ∀ i, |(P.coeff i : ℝ)| ≤ ‖B.coeff i‖ + e) :
    (∑ i : Fin (J + 1), ((P.coeff i.val).natAbs : ℝ)) ≤ mass B + ((J : ℝ) + 1) * e := by
  simp only [Nat.cast_natAbs, Int.cast_abs]
  refine (sum_le_sum (fun i _ => h i.val)).trans ?_
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one, Fin.sum_univ_eq_sum_range (fun i => ‖B.coeff i‖)]
  exact add_le_add_left (sum_le_mass B _) _

/-- Compress one cleared coordinate. Only the coordinate carrying the sign
correction needs a shifted interpolant and hence a rounding allowance. -/
theorem short_coordinate (A : Data x) {r T J a : ℕ} (hd : finrank ℚ K ≤ J)
    (hmass : lagMass x ≤ (A.Cx : ℝ)) (ha : Clears x a) (y : K)
    (hi : ∃ z : K, IsIntegral ℤ z ∧ ∃ c : ℤ, (8 : K)^J * y = (a : K) * z + (c : K))
    (neg : Prop) (hy : ∀ φ : K →+* ℂ,
      ‖φ y - (if neg then desired x φ - 1 else 0)‖ ≤ 2 * (r : ℝ) * A.eta r T J) :
    ShortPoly A r T J y neg := by
  obtain ⟨z, hz, c, hc⟩ := hi
  obtain ⟨q, hq, heq⟩ := ha.2 z hz
  let Q := q + C c
  have hQ : Q.natDegree < finrank ℚ K :=
    (natDegree_add_le _ _).trans_lt (max_lt hq (by rw [natDegree_C]; exact finrank_pos))
  have hQx : Q.eval₂ (Int.castRingHom K) x = (8 : K)^J * y := by
    rw [eval₂_add, eval₂_C, heq, hc, Int.coe_castRingHom]
  have hQφ (φ : K →+* ℂ) : φ (Q.eval₂ (Int.castRingHom K) x) = (8 : ℂ)^J * φ y := by
    rw [hQx, map_mul, map_pow, map_ofNat]
  let node (φ : K →+* ℂ) := φ x
  let v (φ : K →+* ℂ) := φ y - (if neg then desired x φ - 1 else 0)
  let E := Lagrange.interpolate univ node (fun φ => (8 : ℂ)^J * v φ)
  have hn := primitive_inj A.gen
  have hE : mass E ≤ (8 : ℝ)^J * (A.Cx * (2 * (r : ℝ) * A.eta r T J)) :=
    scaled_mass A hmass J v (by unfold Data.eta; positivity) hy
  by_cases hneg : neg
  · let n := J - finrank ℚ K + 1
    let w (φ : K →+* ℂ) := (desired x φ - 1) * ((φ x)⁻¹)^n
    have hw (φ : K →+* ℂ) : w φ * (φ x)^n = desired x φ - 1 ∧ ‖w φ‖ ≤ A.shift J :=
      shifted_value A J φ
    let W := Lagrange.interpolate univ node (fun φ => (8 : ℂ)^J * w φ)
    let B := E + W * X ^ n
    have hdeg (u : (K →+* ℂ) → ℂ) :
        (Lagrange.interpolate univ node u).natDegree ≤ finrank ℚ K - 1 := by
      have h := Lagrange.degree_interpolate_le u hn
      rw [card_univ, Embeddings.card] at h
      exact natDegree_le_of_degree_le h
    have hB : B.natDegree ≤ J := by
      refine (natDegree_add_le _ _).trans (max_le ((hdeg _).trans (by omega))
        (natDegree_mul_le.trans ?_))
      rw [natDegree_X_pow]
      exact (Nat.add_le_add_right (hdeg _) n).trans (by have := finrank_pos (R := ℚ) (M := K); omega)
    have he (φ : K →+* ℂ) : B.eval (φ x) = φ (Q.eval₂ (Int.castRingHom K) x) := by
      have heE : E.eval (φ x) = (8 : ℂ)^J * v φ :=
        Lagrange.eval_interpolate_at_node _ hn (mem_univ φ)
      have heW : W.eval (φ x) = (8 : ℂ)^J * w φ :=
        Lagrange.eval_interpolate_at_node _ hn (mem_univ φ)
      rw [eval_add, eval_mul, heE, heW, eval_pow, eval_X, mul_assoc, (hw φ).1, ← mul_add, hQφ]
      simp only [v, ite_eq_left hneg, sub_add_cancel]
    obtain ⟨P, hPd, hPx, hP⟩ := round_lift A.gen A.fne A.fdeg A.root hd (hQ.le.trans hd) hB he
    refine ⟨P, hPd, hPx.trans hQx, ?_⟩
    have hf : mass (A.f.map (Int.castRingHom ℂ)) = (A.fmass : ℝ) := by
      simp only [mass, support_map_of_injective _ (Int.castRingHom ℂ).injective_int,
        Data.fmass, Nat.cast_sum, Nat.cast_natAbs, Int.cast_abs, coeff_map,
        Int.coe_castRingHom, Complex.norm_intCast]
    have hp : 0 < (A.ρ : ℝ) := lt_trans zero_lt_one (by exact_mod_cast A.rho)
    have hW : mass W ≤ (8 : ℝ)^J * (A.Cx * A.shift J) :=
      scaled_mass A hmass J w (by unfold Data.shift; positivity) (fun φ => (hw φ).2)
    simp only [ite_eq_left hneg]
    refine (sum_coeff_le J P B hP).trans (add_le_add ?_ (by rw [hf]))
    refine (mass_add_le _ _).trans ?_
    rw [mass_mul_X_pow, mul_add, mul_add]
    exact add_le_add hE hW
  · refine ⟨Q, hQ.le.trans hd, hQx, ?_⟩
    have hEq : Q.map (Int.castRingHom ℂ) = E := by
      refine Lagrange.eq_interpolate_of_eval_eq _ hn ?_ ?_
      · rw [card_univ, Embeddings.card]
        exact degree_map_le.trans_lt (degree_le_natDegree.trans_lt (by exact_mod_cast hQ))
      · intro φ _
        rw [eval_conjugate, hQφ]
        simp only [v, ite_eq_right hneg, sub_zero]
    have h : ∀ i, |(Q.coeff i : ℝ)| ≤ ‖E.coeff i‖ + 0 := by
      intro i
      rw [← hEq, coeff_map, Int.coe_castRingHom, Complex.norm_intCast, add_zero]
    simpa only [ite_eq_right hneg, mul_zero, add_zero] using
      (sum_coeff_le J Q E h).trans (add_le_add_left hE _)

end TorsionFields.Budget
