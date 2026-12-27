import Universal.ExactLevels
import Universal.AllArguments
import Universal.Generation

/-! Sections 5 and 6. The actual field at every principal root, the extension
to all primitive arguments and the full set of normalized trace consequences. -/

noncomputable section
namespace TorsionFields
open IntermediateField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {x : K}
  (hx : ‖algebraMap K ℂ x‖ < 1)

/-- The uniform corollary identifies the field, not just its compositum with K(q). -/
theorem uniform_field {n : ℕ} (hn : (6 * Module.finrank ℚ K)^28 ≤ n)
    {q : ℂ} (hq : IsPrimitiveRoot q n) :
    K⟮F (algebraMap K ℂ x) q⟯ = levelField x hx n ⊔ K⟮q⟯ := by
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  have h2 : 2 ≤ n := le_trans (b := 6 * Module.finrank ℚ K)
    (by omega) ((Nat.le_self_pow (by decide : 28 ≠ 0) _).trans hn)
  have : NeZero n := ⟨by omega⟩
  have hz : IsAlgebraic K q := (IsIntegral.of_pow (NeZero.pos n)
    (show IsIntegral K (q^n) by rw [hq.pow_eq_one]; exact isIntegral_one)).isAlgebraic
  have hmem : q ∈ K⟮F (algebraMap K ℂ x) q⟯ := by
    apply (mem_iff_fixed_complex _ hz).mpr
    exact fun σ hs => fix_argument_of_fix_F x hx hn hq σ (hs _ (mem_adjoin_simple_self K _))
  rw [← (exact_fields x hx n h2).joint q hq]
  apply le_antisymm
  · exact IntermediateField.adjoin.mono K _ _ (by simp)
  · apply IntermediateField.adjoin_le_iff.mpr
    exact Set.insert_subset hmem (Set.singleton_subset_iff.mpr (mem_adjoin_simple_self _ _))

variable {L : IntermediateField K ℂ} [FiniteDimensional K L] [IsAbelianGalois K L]

omit [NumberField K] in
include hx in
/-- Once a target has appeared, it remains in every later principal field,
even when consecutive orders do not divide one another. -/
theorem level_contains {J n : ℕ} (hJ : 2 ≤ J) (hc : Covered x L J) (hn : J ≤ n) :
    L ≤ K⟮F (algebraMap K ℂ x) (principal n)⟯ := by
  have : NeZero n := ⟨by omega⟩
  have ht := (mean_trace hx hJ hc hn).1
  have he := exact_fields x hx n (hJ.trans hn)
  rw [he.single,← he.mean]
  exact ht.trans le_sup_left

/-- All conclusions at the same target, including the first admissible frequency
and the explicit single-value threshold for *every* covered frequency. -/
structure Specialization (x : K) (L : IntermediateField K ℂ)
    [FiniteDimensional K L] [IsAbelianGalois K L] : Prop where
  cofinal : ∀ᶠ k in atTop, Covered x L k
  first : ∃ J, (2 ≤ J ∧ Covered x L J) ∧ ∀ j, 2 ≤ j → Covered x L j → J ≤ j
  means : ∀ J, 2 ≤ J → Covered x L J → ∀ n [NeZero n], J ≤ n →
    TraceConclusion L (primitiveMean (algebraMap K ℂ x) n)
  principal : ∀ J, 2 ≤ J → Covered x L J → ∀ n, J ≤ n →
    L ≤ K⟮F (algebraMap K ℂ x) (TorsionFields.principal n)⟯
  individual : ∀ J, 2 ≤ J → Covered x L J → ∀ n : ℕ, threshold K J < n →
    ∀ q : ℂ, IsPrimitiveRoot q n → TraceConclusion L (F (algebraMap K ℂ x) q)
  all_large : ∃ N : ℕ, ∀ n ≥ N, ∀ q : ℂ, IsPrimitiveRoot q n →
    TraceConclusion L (F (algebraMap K ℂ x) q)

include hx in
theorem Coverage.specializes (hc : Coverage x) (hL : Compatible x L) : Specialization x L := by
  have ht := hc L hL
  have he : ∃ k, 2 ≤ k ∧ Covered x L k := ((eventually_ge_atTop 2).and ht).exists
  refine ⟨ht,⟨Nat.find he, Nat.find_spec he,fun j hj hc' => Nat.find_min' he ⟨hj,hc'⟩⟩,
    fun _ hj hcov _ _ hn => mean_trace hx hj hcov hn,
    fun _ hj hcov _ hn => level_contains hx hj hcov hn,
    fun _ hj hcov _ hn _ hq => single_trace hx hj hcov hn hq,?_⟩
  obtain ⟨J,hJ,hcov⟩ := he
  obtain ⟨N,hN⟩ := exists_nat_gt (threshold K J)
  exact ⟨N,fun _ hn _ hq => single_trace hx hJ hcov (hN.trans_le (by exact_mod_cast hn)) hq⟩

end TorsionFields
