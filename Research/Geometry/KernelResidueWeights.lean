import Research.Geometry.KernelResidueBasic

/-! Lift a Frobenius-equivariant residue tuple in the common row kernel to integral
weights whose cyclic norm has exactly the prescribed residues. -/

noncomputable section
namespace TorsionFields.Geometry.KernelResidue

open TorsionFields.Rigidity.CM Finset
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

private lemma prod_const_zpow {ι G : Type} [CommGroup G] (g : G) (s : Finset ι) (a : ι → ℤ) :
    ∏ i ∈ s, g ^ a i = g ^ ∑ i ∈ s, a i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [prod_insert hi, sum_insert hi, zpow_add, ih]

/-- The logarithms can be lifted *simultaneously*, with no residual row multiples. -/
private lemma exists_row_log {G : Type} [CommGroup G] (z : Emb K → G)
    (hB : ∀ B ∈ allRows K, ∏ i ∈ univ.filter (· ∈ B), z i = 1)
    (g : G) (hg : ∀ x : G, x ∈ Subgroup.zpowers g) :
    ∃ t : Emb K → ℤ, (∀ i, g ^ t i = z i) ∧ ∀ B ∈ allRows K, ∑ i, indicator B i * t i = 0 := by
  choose a ha using fun i => Subgroup.mem_zpowers_iff.mp (hg (z i))
  have he (B : Row K) : g ^ (∑ i, indicator B i * a i) = ∏ i ∈ univ.filter (· ∈ B), z i := by
    rw [← prod_const_zpow, prod_filter]
    refine prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ B <;> simp [indicator, hi, ha]
  have hz (B : Row K) (hb : B ∈ allRows K) :
      ∑ i, (indicator B i : ZMod (orderOf g)) * (a i : ZMod (orderOf g)) = 0 := by
    have h := zpow_eq_zpow_iff_modEq.mp ((he B).trans ((hB B hb).trans (zpow_zero g).symm))
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_zero] using
      (ZMod.intCast_eq_intCast_iff _ _ _).mpr h
  obtain ⟨t, ht, htB⟩ := exists_lift_allRows (fun i => (a i : ZMod (orderOf g))) hz
  exact ⟨t, fun i => (zpow_eq_zpow_iff_modEq.mpr
    ((ZMod.intCast_eq_intCast_iff _ _ _).mp (ht i))).trans (ha i), htB⟩

private lemma sum_act_eq_zero (σ : Gal(D K/ℚ)) {t : Emb K → ℤ}
    (ht : ∀ B ∈ allRows K, ∑ i, indicator B i * t i = 0) {B : Row K} (hB : B ∈ allRows K) :
    ∑ i, indicator B i * t (act K σ⁻¹ i) = 0 := by
  rw [← Equiv.sum_comp (actEquiv K σ) (fun i => indicator B i * t (act K σ⁻¹ i))]
  refine Eq.trans ?_ (ht _ (act_preimage_allRows K σ hB))
  refine sum_congr rfl fun i _ => ?_
  rw [actEquiv_apply, ← act_mul, inv_mul_cancel, act_one]
  by_cases hi : act K σ i ∈ B <;> simp [indicator, hi]

/-- The divided difference of the lifted logarithms remains in the exact row kernel. -/
private lemma difference_orthogonal {σ : Gal(D K/ℚ)} {m p : ℤ} (hm : m ≠ 0)
    {t w : Emb K → ℤ} (ht : ∀ B ∈ allRows K, ∑ i, indicator B i * t i = 0)
    (hw : ∀ i, m * w i = p * t (act K σ⁻¹ i) - t i) {B : Row K} (hB : B ∈ allRows K) :
    ∑ i, indicator B i * w i = 0 := by
  apply mul_left_cancel₀ hm
  rw [mul_zero, mul_sum]
  calc
    _ = p * (∑ i, indicator B i * t (act K σ⁻¹ i)) - ∑ i, indicator B i * t i := by
      rw [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_left_comm m, hw, mul_sub, mul_left_comm p]
    _ = 0 := by rw [sum_act_eq_zero σ ht hB, ht B hB, mul_zero, sub_zero]

/-- The cyclic sum of the divided difference telescopes to the original logarithm. -/
private lemma norm_difference {σ : Gal(D K/ℚ)} {h : ℕ} (hσ : σ ^ h = 1)
    {m p : ℤ} (hm : m ≠ 0) (hmp : m = p ^ h - 1) {t w : Emb K → ℤ}
    (hw : ∀ i, m * w i = p * t (act K σ⁻¹ i) - t i) (i : Emb K) :
    ∑ n : Fin h, p ^ n.val * w (act K ((σ ^ n.val)⁻¹) i) = t i := by
  let F (n : ℕ) := p ^ n * t (act K ((σ ^ n)⁻¹) i)
  apply mul_left_cancel₀ hm
  rw [Fin.sum_univ_eq_sum_range (fun n => p ^ n * w (act K ((σ ^ n)⁻¹) i)), mul_sum]
  calc
    _ = ∑ n ∈ range h, (F (n + 1) - F n) := by
      refine sum_congr rfl fun n _ => ?_
      dsimp only [F]
      rw [mul_left_comm m, hw, mul_sub, pow_succ p, pow_succ σ, mul_inv_rev, act_mul,
        mul_assoc]
    _ = F h - F 0 := sum_range_sub _ _
    _ = m * t i := by simp [F, hσ, hmp, sub_mul]

/-- For any generator of the residue units, an equivariant tuple satisfying the row tests
is a cyclic Frobenius product of powers of the generator, with integral exponents satisfying
the very same rows. Only the cardinality of the residue field is needed. -/
theorem exists_weights (K : Type) [Field K] [NumberField K] {k : Type} [Field k] [Fintype k]
    {p h : ℕ} (hcard : Fintype.card k = p ^ h) (σ : Gal(D K/ℚ)) (hσ : σ ^ h = 1)
    (z : Emb K → kˣ) (hz : ∀ i, z (act K σ i) = z i ^ p)
    (hB : ∀ B ∈ allRows K, ∏ i ∈ univ.filter (· ∈ B), z i = 1)
    (g : kˣ) (hg : ∀ x : kˣ, x ∈ Subgroup.zpowers g) :
    ∃ w : Emb K → ℤ, (∀ B ∈ allRows K, ∑ i, indicator B i * w i = 0) ∧
      ∀ i, ∏ n : Fin h, (g ^ (p ^ n.val)) ^ w (act K ((σ ^ n.val)⁻¹) i) = z i := by
  obtain ⟨t, ht, htB⟩ := exists_row_log z hB g hg
  have hd (i : Emb K) : (orderOf g : ℤ) ∣ (p : ℤ) * t (act K σ⁻¹ i) - t i := by
    apply Int.modEq_iff_dvd.mp
    rw [← zpow_eq_zpow_iff_modEq, mul_comm, zpow_mul, zpow_natCast, ht, ht, ← hz,
      ← act_mul, mul_inv_cancel, act_one]
  choose w hw using hd
  have hm : (orderOf g : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (orderOf_pos g).ne'
  have hmp : (orderOf g : ℤ) = (p : ℤ) ^ h - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units, Nat.card_eq_fintype_card,
      Nat.cast_sub Fintype.card_pos, hcard, Nat.cast_pow, Nat.cast_one]
  refine ⟨w, fun _ hb => difference_orthogonal hm htB (fun i => (hw i).symm) hb, fun i => ?_⟩
  rw [← ht i, ← norm_difference hσ hm hmp (fun i => (hw i).symm) i, ← prod_const_zpow]
  refine prod_congr rfl fun n _ => ?_
  rw [zpow_mul, ← Nat.cast_pow, zpow_natCast]

#print axioms exists_weights

end TorsionFields.Geometry.KernelResidue
