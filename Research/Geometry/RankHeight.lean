import Research.Geometry.RankData
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
import Mathlib.Topology.Algebra.Valued.NormedValued
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.Analysis.Normed.Algebra.Ultra

/-! A uniform upper bound for the p-adic order of a nonzero interpolation minor. -/
noncomputable section
namespace TorsionFields.Geometry.RankTest
open scoped Classical NumberField

variable {D : Type} [Field D] [NumberField D] {p : ℕ} [Fact p.Prime]
  {n r L S c : ℕ}

private structure Controlled (z : D) (c : ℕ) : Prop where
  integral : IsIntegral ℤ z
  arch : ∀ σ : D →ₐ[ℚ] ℂ, ‖σ z‖ ≤ 2 ^ c

private lemma prod_bound {α : Type} [Fintype α] (f : α → ℂ) (h : ∀ i, ‖f i‖ ≤ 2 ^ c) :
    ‖∏ i, f i‖ ≤ 2 ^ (c * Fintype.card α) := by
  rw [norm_prod, pow_mul, ← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => h i)

private lemma controlled_prod (f : Fin n → D) (h : ∀ i, Controlled (f i) c) :
    Controlled (∏ i, f i) (c * n) := by
  refine ⟨IsIntegral.prod _ (fun i _ => (h i).integral), fun σ => ?_⟩
  rw [map_prod]
  simpa only [Fintype.card_fin] using prod_bound (fun i => σ (f i)) (fun i => (h i).arch σ)

variable {F : Type*} [NormedField F] [IsUltrametricDist F]

omit [NumberField D] in
lemma padic_le_one (ι : D →+* F) {z : D} (h : IsIntegral ℤ z) : ‖ι z‖ ≤ 1 := by
  let v := NormedField.valuation (K := F)
  have hz : IsIntegral v.integer (ι z) := (h.map ι.toIntAlgHom).tower_top
  exact (Valuation.integer.integers v).isIntegral_iff_v_le_one.mp hz

variable [NormedAlgebra ℚ_[p] F]

/-- The integral norm is divisible by the element, even without a Galois hypothesis. -/
private lemma order_le (ι : D →+* F) {z : D} (h : Controlled z c) (hz : z ≠ 0)
    {m : ℕ} (hm : ‖ι z‖ ≤ (p : ℝ)⁻¹ ^ m) : m ≤ c * Fintype.card (D →ₐ[ℚ] ℂ) := by
  let a : 𝓞 D := ⟨z, h.integral⟩
  let N := Algebra.intNorm ℤ (𝓞 D) a
  have hN : (N : ℚ) = Algebra.norm ℚ z :=
    Algebra.algebraMap_intNorm (A := ℤ) (K := ℚ) (L := D) a
  have hN0 : N ≠ 0 := by
    intro he
    rw [he, Int.cast_zero] at hN
    exact (Algebra.norm_ne_zero_iff.mpr hz) hN.symm
  obtain ⟨w, hw⟩ := Algebra.dvd_algebraMap_intNorm_self ℤ (𝓞 D) a
  have hdiv : (N : F) = ι z * ι (w : D) := by
    let f := ι.comp (algebraMap (𝓞 D) D)
    have he : f (N : 𝓞 D) = f (a * w) := congrArg f hw
    rw [map_intCast, map_mul] at he
    exact he
  have hdvd : (p : ℤ) ^ m ∣ N := by
    rw [← Padic.norm_int_le_pow_iff_dvd, zpow_neg, zpow_natCast, ← inv_pow,
      ← norm_algebraMap' F (N : ℚ_[p]), map_intCast, hdiv, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (padic_le_one ι w.isIntegral_coe)).trans hm
  have hlo : p ^ m ≤ N.natAbs := by
    apply Nat.le_of_dvd (Int.natAbs_pos.mpr hN0)
    simpa only [Int.natAbs_pow, Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hdvd
  have hhi : (N.natAbs : ℝ) ≤ 2 ^ (c * Fintype.card (D →ₐ[ℚ] ℂ)) := by
    calc
      _ = ‖algebraMap ℚ ℂ (Algebra.norm ℚ z)‖ := by
        rw [← hN]
        change _ = ‖((N : ℚ) : ℂ)‖
        rw [Rat.cast_intCast, Complex.norm_intCast, Nat.cast_natAbs, Int.cast_abs]
      _ ≤ _ := by
        rw [Algebra.norm_eq_prod_embeddings]
        exact prod_bound (fun σ : D →ₐ[ℚ] ℂ => σ z) h.arch
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  exact (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le m).trans
    (hlo.trans (by exact_mod_cast hhi))

private lemma common_bound (x : Fin r → Fin n → D) :
    ∃ b c : ℕ, b ≠ 0 ∧ Controlled (b : D) c ∧ ∀ i j, Controlled ((b : D) * x i j) c := by
  obtain ⟨d, hd, hx⟩ := exists_integral_multiples ℤ ℚ
    (Finset.univ.image fun t : Fin r × Fin n => x t.1 t.2)
  let b := d.natAbs
  have hint (i j) : IsIntegral ℤ ((b : D) * x i j) := by
    have hi := hx (x i j) (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩)
    rw [zsmul_eq_mul] at hi
    rcases (Int.natAbs_eq_iff (a := d) (n := b)).mp rfl with he | he
    · simpa only [he, Int.cast_natCast] using hi
    · simpa only [he, Int.cast_neg, Int.cast_natCast, neg_mul, neg_neg] using hi.neg
  let f : Option (Fin r × Fin n) → D
    | none => b
    | some (i, j) => (b : D) * x i j
  obtain ⟨B, hB⟩ := (Set.finite_range fun t : Option (Fin r × Fin n) × (D →ₐ[ℚ] ℂ) =>
    ‖t.2 (f t.1)‖).bddAbove
  obtain ⟨c, hc⟩ := pow_unbounded_of_one_lt B (by norm_num : (1 : ℝ) < 2)
  have hf (t) (σ : D →ₐ[ℚ] ℂ) : ‖σ (f t)‖ ≤ 2 ^ c := (hB ⟨(t, σ), rfl⟩).trans hc.le
  exact ⟨b, c, Int.natAbs_ne_zero.mpr hd, ⟨isIntegral_natCast b, hf none⟩,
    fun i j => ⟨hint i j, hf (some (i, j))⟩⟩

private lemma controlled_factor {b z : D} (hb : Controlled b c) (hz : Controlled (b * z) c)
    {k N : ℕ} (hk : k ≤ N) : Controlled (b ^ N * z ^ k) (c * N) := by
  have he : b ^ N * z ^ k = b ^ (N - k) * (b * z) ^ k := by
    rw [mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hk]
  rw [he]
  refine ⟨(hb.integral.pow _).mul (hz.integral.pow _), fun σ => ?_⟩
  rw [map_mul, map_pow, map_pow, norm_mul, norm_pow, norm_pow, pow_mul]
  calc
    _ ≤ ((2 : ℝ) ^ c) ^ (N - k) * (2 ^ c) ^ k := by
      gcongr
      · exact hb.arch σ
      · exact hz.arch σ
    _ = _ := by rw [← pow_add, Nat.sub_add_cancel hk]

private lemma controlled_entry {b : D} {x : Fin r → Fin n → D} (hb : Controlled b c)
    (hx : ∀ i j, Controlled (b * x i j) c) (v : Box r S) (a : Box n L) :
    Controlled (b ^ (S * L * r * n) * mon (boxPoint x v) a) (c * (S * L) * r * n) := by
  have he : b ^ (S * L * r * n) * mon (boxPoint x v) a =
      ∏ j, ∏ i, b ^ (S * L) * x i j ^ ((v i).val * (a j).val) := by
    simp only [mon, boxPoint, word, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, pow_mul, Finset.prod_pow]
  rw [he]
  exact controlled_prod _ fun j => controlled_prod _ fun i =>
    controlled_factor hb (hx i j) (Nat.mul_le_mul (v i).isLt.le (a j).isLt.le)

private lemma controlled_det (A : Matrix (Box n L) (Box n L) D)
    (h : ∀ i j, Controlled (A i j) c) : Controlled A.det ((L * n + c) * L ^ n) := by
  refine ⟨IsIntegral.det fun i j => (h i j).integral, fun σ => ?_⟩
  have hd := Matrix.det_le (A := σ.toRingHom.mapMatrix A)
    (abv := NormedField.toAbsoluteValue ℂ) (x := 2 ^ c) (fun i j => (h i j).arch σ)
  rw [card_box, nsmul_eq_mul, ← RingHom.map_det] at hd
  have hf : (L ^ n).factorial ≤ (2 ^ (L * n)) ^ (L ^ n) := by
    rw [pow_mul]
    exact (Nat.factorial_le_pow _).trans
      (Nat.pow_le_pow_left (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _) _)
  apply hd.trans
  rw [pow_mul, pow_add, mul_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hf) (by positivity)

/-- In every normed extension of `ℚ_[p]`, the order of a nonzero interpolation
minor is bounded by the number of columns times the two box widths, up to a constant. -/
theorem minor_height (ι : D →+* F) (x : Fin r → Fin n → D) :
    ∃ C : ℕ, ∀ {L S : ℕ}, 0 < L → 0 < S → ∀ u : Box n L → Box r S,
      (minor x u).det ≠ 0 → ∀ m : ℕ, ‖ι (minor x u).det‖ ≤ (p : ℝ)⁻¹ ^ m →
        m ≤ C * L ^ n * S * L := by
  obtain ⟨b, c, hb0, hb, hx⟩ := common_bound x
  let d := Fintype.card (D →ₐ[ℚ] ℂ)
  refine ⟨(n + c * r * n) * d, ?_⟩
  intro L S _ hS u hu m hm
  let t := (b : D) ^ (S * L * r * n)
  have ht : t ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hb0)
  have hA := controlled_det (c := c * (S * L) * r * n) (t • minor x u)
    (fun i j => controlled_entry hb hx (u i) j)
  rw [Matrix.det_smul, card_box] at hA
  have hp : ‖ι (t ^ (L ^ n) * (minor x u).det)‖ ≤ (p : ℝ)⁻¹ ^ m := by
    rw [map_mul, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (padic_le_one ι ((hb.integral.pow (S * L * r * n)).pow _))).trans hm
  calc
    m ≤ ((L * n + c * (S * L) * r * n) * L ^ n) * d :=
      order_le ι hA (mul_ne_zero (pow_ne_zero _ ht) hu) hp
    _ ≤ ((S * L * n + c * (S * L) * r * n) * L ^ n) * d := by
      gcongr
      exact Nat.le_mul_of_pos_left L hS
    _ = _ := by ring

#print axioms minor_height

end TorsionFields.Geometry.RankTest
