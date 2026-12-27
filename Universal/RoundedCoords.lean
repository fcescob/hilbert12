import Universal.Budget
import Universal.GridAssembly

noncomputable section
namespace TorsionFields.Budget
open Finset NumberField Polynomial
open scoped Classical

/-- The normalized inverse transform does not increase a uniform error bound. -/
private lemma coord_bound {m : ℕ} [NeZero m] (b : Fin m → ℂ) {B : ℝ}
    (hb : ∀ t : ℂ, t^m = 1 → ‖∑ i, b i * t^i.val‖ ≤ B) (j : Fin m) : ‖b j‖ ≤ B := by
  have hζ := Complex.norm_eq_one_of_pow_eq_one (principal_primitive m).pow_eq_one (NeZero.ne m)
  rw [← extract_coord b j]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _s : Fin m, B / m := by
      refine sum_le_sum fun s _ => ?_
      rw [norm_mul, inverseWeight, norm_div, norm_inv, norm_pow, norm_pow, hζ, one_pow,
        one_pow, inv_one, Complex.norm_natCast, ← mul_div_assoc, mul_one]
      exact div_le_div_of_nonneg_right (hb _ (by
        rw [pow_right_comm, (principal_primitive m).pow_eq_one, one_pow])) (Nat.cast_nonneg _)
    _ = B := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne m))]

private lemma scaled_value {m : ℕ} [NeZero m] (a J : ℕ) (u v : ℂ) :
    (a:ℂ) * ((↑(2^(3*J%m) * (a*m)^(m-1) : ℕ) : ℂ) * u * ((2:ℂ)^(3*J/m) * v)^m) =
      (8:ℂ)^J * ((((a*m : ℕ):ℂ)^m / m) * u * v^m) := by
  have h8 : (8:ℂ)^J = 2^(3*J%m) * (2^(3*J/m))^m := by
    rw [← pow_mul, Nat.mul_comm (3*J/m), ← pow_add, Nat.mod_add_div, pow_mul]
    norm_num
  have hs : ((a*m : ℕ):ℂ)^m / m = a * ((a*m : ℕ):ℂ)^(m-1) := by
    apply (div_eq_iff (Nat.cast_ne_zero.mpr (NeZero.ne m))).mpr
    have he := pow_succ (↑(a*m):ℂ) (m-1)
    rw [Nat.sub_add_cancel (NeZero.pos m)] at he
    rw [he, Nat.cast_mul]
    ring
  rw [h8, hs, mul_pow _ v, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  ring

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {x : K}

/-- Reserve the factor `a` for clearing the integral lattice, and absorb the
remaining dyadic exponent and Fourier denominator before grouping modulo `m`. -/
theorem coords_of_rounded (A : Data x) {r T J a : ℕ} (p : Packet x r T) (ha : 0 < a)
    {V : K[X]} (hV : Rounded A p J a V) : ∃ y : Fin p.m → K, Coords A p J a V y := by
  let W := C ((2:K)^(3*J/p.m)) * V
  let N := 2^(3*J%p.m) * (a*p.m)^(p.m-1)
  let P := C (N:K) * p.U * W^p.m
  have hint (i : ℕ) : IsIntegral ℤ (P.coeff i) := by
    let L := lifts (algebraMap (𝓞 K) K)
    have hw : W ∈ L := (lifts_iff_coeff_lifts _).2 fun j => by
      simp only [W, coeff_C_mul]
      exact ⟨⟨_, hV.integral j⟩, rfl⟩
    have hu : p.U ∈ L := (lifts_iff_coeff_lifts _).2 fun j => ⟨⟨_, p.integral j⟩, rfl⟩
    have hp : P ∈ L := L.mul_mem (L.mul_mem (C'_mem_lifts ⟨↑N, map_natCast _ _⟩) hu)
      (L.pow_mem hw p.m)
    obtain ⟨b, hb⟩ := (lifts_iff_coeff_lifts _).mp hp i
    rw [← hb]
    exact RingOfIntegers.isIntegral_coe b
  let y (j : Fin p.m) := grouped P j / ((8:K)^J / a) - if j = 0 then 1 else 0
  have scale (j : Fin p.m) :
      (8:K)^J * y j = (a:K) * grouped P j - if j = 0 then (8:K)^J else 0 := by
    have ha' : (a:K) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
    dsimp [y]
    rw [mul_sub, mul_ite, mul_one, mul_zero]
    congr 1
    field_simp
  have values (φ : K →+* ℂ) (t : ℂ) (ht : t^p.m = 1) :
      1 + ∑ j, φ (y j) * t^j.val =
        (((a*p.m : ℕ):ℂ)^p.m / p.m) * p.U.eval₂ φ t * (V.eval₂ φ t)^p.m := by
    have h : (a:ℂ) * P.eval₂ φ t = (8:ℂ)^J *
        ((((a*p.m : ℕ):ℂ)^p.m / p.m) * p.U.eval₂ φ t * (V.eval₂ φ t)^p.m) := by
      simp only [P, W, eval₂_mul, eval₂_C, eval₂_pow, map_pow φ, map_ofNat φ, map_natCast φ]
      exact scaled_value a J _ _
    have hs (j : Fin p.m) : (8:ℂ)^J * φ (y j) =
        (a:ℂ) * φ (grouped P j) - if j = 0 then (8:ℂ)^J else 0 := by
      simpa only [map_mul, map_pow, map_ofNat, map_sub, map_natCast, apply_ite φ,
        map_zero] using congrArg φ (scale j)
    rw [← eq_sub_iff_add_eq']
    apply mul_left_cancel₀ (pow_ne_zero J (by norm_num : (8:ℂ) ≠ 0))
    rw [mul_sum, mul_sub, ← h, mul_one]
    simp_rw [← mul_assoc, hs, sub_mul, sum_sub_distrib, ite_mul, zero_mul,
      sum_ite_eq', ite_eq_left (mem_univ _), Fin.val_zero, pow_zero, mul_one]
    simp_rw [mul_assoc, ← mul_sum, eval_grouped φ _ ht]
  refine ⟨y, ?_, values, ?_⟩
  · intro j
    refine ⟨grouped P j, IsIntegral.sum _ (fun i _ => hint i),
      if j = 0 then -(8:ℤ)^J else 0, ?_⟩
    rw [scale]
    split <;> simp [sub_eq_add_neg]
  intro j φ
  simp only [Fin.val_eq_zero_iff]
  refine coord_bound (fun i => φ (y i) - if i = 0 then desired x φ - 1 else 0) ?_ j
  intro t ht
  simp_rw [sub_mul, sum_sub_distrib, ite_mul, zero_mul, sum_ite_eq',
    ite_eq_left (mem_univ _), Fin.val_zero, pow_zero, mul_one]
  rw [sub_sub_eq_add_sub, add_comm, values φ t ht]
  exact hV.near φ t ht

end TorsionFields.Budget
