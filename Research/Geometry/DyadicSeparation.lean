import Research.Geometry.Dimension

/-! The dyadic cyclotomic tower misses even the real cyclotomic field. -/

noncomputable section
namespace TorsionFields.Geometry.Dyadic
open IntermediateField

private lemma primitive_degree {n : ℕ} [NeZero n] {z : ℂ} (hz : IsPrimitiveRoot z n) :
    Module.finrank ℚ ℚ⟮z⟯ = n.totient := by
  have hi : IsIntegral ℚ z := (hz.isIntegral (NeZero.pos n)).tower_top
  rw [adjoin.finrank hi, ← hz.minpoly_eq_cyclotomic_of_irreducible
    (Polynomial.cyclotomic.irreducible_rat (NeZero.pos n)), Polynomial.natDegree_cyclotomic]

/-- Every element lies at a finite level of degree a power of two. -/
private lemma finite_layer {z : ℂ} (hz : z ∈ adjoin ℚ {x : ℂ | ∃ k : ℕ, x ^ (2 ^ k) = 1}) :
    ∃ (k : ℕ) (E : IntermediateField ℚ ℂ), z ∈ E ∧ Module.finrank ℚ E = 2 ^ k := by
  let L (k : ℕ) := adjoin ℚ {x : ℂ | x ^ (2 ^ (k + 1)) = 1}
  have hm : Monotone L := by
    intro i j hij
    refine adjoin.mono _ _ _ fun x hx => orderOf_dvd_iff_pow_eq_one.mp ?_
    exact (orderOf_dvd_iff_pow_eq_one.mpr hx).trans (pow_dvd_pow 2 (Nat.succ_le_succ hij))
  have h : adjoin ℚ {x : ℂ | ∃ k : ℕ, x ^ (2 ^ k) = 1} ≤ ⨆ k, L k := by
    apply adjoin_le_iff.mpr
    rintro x ⟨k, hk⟩
    apply le_iSup L k
    refine subset_adjoin _ _ ?_
    change x ^ (2 ^ (k + 1)) = 1
    rw [pow_succ, pow_mul, hk, one_pow]
  have hz' := h hz
  rw [← SetLike.mem_coe, coe_iSup_of_directed hm.directed_le, Set.mem_iUnion] at hz'
  obtain ⟨k, hk⟩ := hz'
  obtain ⟨u, hu⟩ : ∃ u : ℂ, IsPrimitiveRoot u (2 ^ (k + 1)) :=
    ⟨_, Complex.isPrimitiveRoot_exp (2 ^ (k + 1)) (by positivity)⟩
  have hL : L k ≤ ℚ⟮u⟯ := by
    apply adjoin_le_iff.mpr
    intro x hx
    obtain ⟨j, _, rfl⟩ := hu.eq_pow_of_pow_eq_one hx
    exact pow_mem (mem_adjoin_simple_self ℚ u) j
  refine ⟨k, ℚ⟮u⟯, hL hk, ?_⟩
  simp [primitive_degree hu, Nat.totient_prime_pow_succ Nat.prime_two]

/-- A primitive seventh root has degree six, which cannot divide a dyadic degree. -/
theorem not_fullCyclotomic_le :
    ¬ fullCyclotomic ℚ ≤ adjoin ℚ {z : ℂ | ∃ k : ℕ, z ^ (2 ^ k) = 1} := by
  intro h
  obtain ⟨z, hz⟩ : ∃ z : ℂ, IsPrimitiveRoot z 7 :=
    ⟨_, Complex.isPrimitiveRoot_exp 7 (by decide)⟩
  have hm : z ∈ fullCyclotomic ℚ := subset_adjoin _ _ (hz.isOfFinOrder (by decide))
  obtain ⟨k, E, he, hd⟩ := finite_layer (h hm)
  have hdiv := finrank_dvd_of_le_right (adjoin_simple_le_iff.mpr he)
  rw [primitive_degree hz, Nat.totient_prime (by decide : Nat.Prime 7), hd] at hdiv
  exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow ((by decide : 3 ∣ 7 - 1).trans hdiv))

/-- Since `I` already belongs to the dyadic tower, adjoining all traces would give all roots. -/
theorem not_realCyclotomic_le :
    ¬ realCyclotomic ℚ ≤ adjoin ℚ {z : ℂ | ∃ k : ℕ, z ^ (2 ^ k) = 1} := by
  intro h
  apply not_fullCyclotomic_le
  rw [fullCyclotomic_eq]
  exact sup_le (adjoin_simple_le_iff.mpr (subset_adjoin _ _ ⟨2, Complex.I_pow_four⟩)) h

#print axioms not_fullCyclotomic_le
#print axioms not_realCyclotomic_le
end TorsionFields.Geometry.Dyadic
