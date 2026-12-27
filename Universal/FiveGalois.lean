import Universal.FiveGenerator
import Universal.FivePeriod
import Universal.FiveEisenstein
import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

noncomputable section
namespace TorsionFields.Five
open IntermediateField Polynomial
open scoped Classical

theorem aeval_w : aeval w cubic = 0 := by
  rw [← rootAt_zero]
  exact aeval_rootAt norm_X₀_lt_one block_eval scaled_one scaled_two 0

theorem minpoly_w : minpoly ℚ w = cubic :=
  (minpoly.eq_of_irreducible_of_monic cubic_irreducible aeval_w cubic_monic).symm

theorem w_int : IsIntegral ℚ w := ⟨cubic, cubic_monic, aeval_w⟩

theorem w_int_K : IsIntegral K w := w_int.tower_top

instance : FiniteDimensional K L := adjoin.finiteDimensional w_int_K

instance : FiniteDimensional ℚ L := FiniteDimensional.trans ℚ K L

theorem w_mem_L : w ∈ L := mem_adjoin_simple_self K w

theorem A_mem_L : A ∈ L := by
  have hu : (u : ℂ) ≠ 0 := (map_ne_zero (algebraMap K ℂ)).mpr u_ne_zero
  have he : A = (w / (u : ℂ) + 1) / 3 := by
    rw [w, mul_div_cancel_left₀ _ hu]
    ring
  rw [he]
  exact div_mem (add_mem (div_mem w_mem_L (L.algebraMap_mem u)) (one_mem _)) (ofNat_mem _ _)

theorem adjoin_A : K⟮A⟯ = L := by
  refine le_antisymm (adjoin_simple_le_iff.mpr A_mem_L) (adjoin_simple_le_iff.mpr ?_)
  exact mul_mem (K⟮A⟯.algebraMap_mem u)
    (sub_mem (mul_mem (ofNat_mem _ _) (mem_adjoin_simple_self K A)) (one_mem _))

private lemma minpoly_w_dvd : minpoly K w ∣ cubic.map (algebraMap ℚ K) := by
  rw [← minpoly_w]
  exact minpoly.dvd_map_of_isScalarTower ℚ K w

-- The rational cubic subfield forces 3 to divide the relative degree.
theorem finrank_L : Module.finrank K L = 3 := by
  have hd := finrank_dvd_of_le_right (show ℚ⟮w⟯ ≤ L.restrictScalars ℚ from
    adjoin_simple_le_iff.mpr w_mem_L)
  rw [adjoin.finrank w_int, minpoly_w, cubic_natDegree] at hd
  change 3 ∣ Module.finrank ℚ L at hd
  rw [← Module.finrank_mul_finrank ℚ K L, finrank_K] at hd
  have h3 := (show Nat.Coprime 3 2 by decide).dvd_of_dvd_mul_left hd
  refine le_antisymm ?_ (Nat.le_of_dvd Module.finrank_pos h3)
  have h := natDegree_le_of_dvd minpoly_w_dvd (cubic_monic.map _).ne_zero
  rw [natDegree_map, cubic_natDegree] at h
  exact (adjoin.finrank w_int_K).le.trans h

theorem finrank_L_rat : Module.finrank ℚ L = 6 := by
  rw [← Module.finrank_mul_finrank ℚ K L, finrank_K, finrank_L]

theorem minpoly_w_K : minpoly K w = cubic.map (algebraMap ℚ K) := by
  refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic w_int_K) (cubic_monic.map _)
    minpoly_w_dvd ?_).symm
  rw [natDegree_map, cubic_natDegree, ← adjoin.finrank w_int_K]
  exact finrank_L.ge

theorem rootSet_cubic : cubic.rootSet ℂ = Set.range rootAt := by
  refine Set.Subset.antisymm ?_ ?_
  · intro z hz
    have hr := Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly (F := K) (K := L) ℂ
      (AdjoinSimple.gen K w)
    erw [minpoly_gen K w, minpoly_w_K, rootSet_map] at hr
    rw [← hr] at hz
    obtain ⟨ψ, hψ⟩ := hz
    obtain ⟨σ, hσ⟩ := exists_complex_aut_between L.val ψ
    exact ⟨_, (map_w norm_X₀_lt_one σ).symm.trans ((hσ (AdjoinSimple.gen K w)).trans hψ)⟩
  · rintro _ ⟨j, rfl⟩
    exact mem_rootSet.mpr ⟨cubic_monic.ne_zero,
      aeval_rootAt norm_X₀_lt_one block_eval scaled_one scaled_two j⟩

theorem rootAt_mem_L (j : ZMod 3) : rootAt j ∈ L := by
  have step (i : ZMod 3) (hi : rootAt i ∈ L) : rootAt (i + 1) ∈ L := by
    have h := rootAt_succ norm_X₀_lt_one block_eval scaled_one scaled_two i
    rw [← mul_div_cancel_left₀ (rootAt (i + 1)) (by norm_num : (2 : ℂ) ≠ 0), h]
    have hp := L.natCast_mem p
    exact div_mem (add_mem (neg_mem hi) (div_mem (mul_mem
      (mul_mem (mul_mem (ofNat_mem _ _) (ofNat_mem _ _)) hp) (L.algebraMap_mem sqrtThree))
      (sub_mem (pow_mem hi 2) hp))) (ofNat_mem _ _)
  have h₀ : rootAt 0 ∈ L := rootAt_zero.symm ▸ w_mem_L
  have h₁ : rootAt 1 ∈ L := step 0 h₀
  rcases (show ∀ i : ZMod 3, i = 0 ∨ i = 1 ∨ i = 1 + 1 by decide) j with rfl | rfl | rfl
  · exact h₀
  · exact h₁
  · exact step 1 h₁

-- Inverting the oriented conjugate formula recovers the quadratic generator.
theorem s_eq_roots : s = (2 * rootAt 1 + w) * (w ^ 2 - p) / (2 * 37 * (p : ℂ)) := by
  have hd : w ^ 2 - p ≠ 0 := by
    intro h
    have he : aeval w ((X : ℚ[X]) ^ 2 - C (p : ℚ)) = 0 := by
      rw [map_sub, map_pow, aeval_X, aeval_C, map_natCast, h]
    have hdeg := natDegree_le_of_dvd (minpoly.dvd ℚ w he)
      (monic_X_pow_sub_C _ (by decide)).ne_zero
    rw [minpoly_w, cubic_natDegree, natDegree_X_pow_sub_C] at hdeg
    exact absurd hdeg (by decide)
  have h := rootAt_succ norm_X₀_lt_one block_eval scaled_one scaled_two 0
  rw [zero_add, rootAt_zero, ← sub_eq_iff_eq_add', sub_neg_eq_add, eq_div_iff hd] at h
  rw [eq_div_iff (by norm_num [p] : (2 * 37 * (p : ℂ)) ≠ 0), h, mul_comm]

theorem adjoin_cubic_roots : L.restrictScalars ℚ = adjoin ℚ (cubic.rootSet ℂ) := by
  rw [rootSet_cubic]
  have hw : w ∈ adjoin ℚ (Set.range rootAt) :=
    subset_adjoin _ _ (Set.mem_range.mpr ⟨0, rootAt_zero⟩)
  have h₁ : rootAt 1 ∈ adjoin ℚ (Set.range rootAt) := subset_adjoin _ _ (Set.mem_range_self 1)
  have hp := (adjoin ℚ (Set.range rootAt)).natCast_mem p
  have hs : s ∈ adjoin ℚ (Set.range rootAt) := by
    rw [s_eq_roots]
    exact div_mem (mul_mem (add_mem (mul_mem (ofNat_mem _ _) h₁) hw) (sub_mem (pow_mem hw 2) hp))
      (mul_mem (mul_mem (ofNat_mem _ _) (ofNat_mem _ _)) hp)
  refine le_antisymm ?_ (adjoin_le_iff.mpr (Set.range_subset_iff.mpr rootAt_mem_L))
  rw [L, K, adjoin_adjoin_left, adjoin_le_iff]
  exact Set.union_subset (Set.singleton_subset_iff.mpr hs) (Set.singleton_subset_iff.mpr hw)

instance : IsSplittingField ℚ L cubic := by
  change IsSplittingField ℚ (L.restrictScalars ℚ) cubic
  rw [adjoin_cubic_roots]
  exact adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)

instance : IsGalois ℚ L := IsGalois.of_separable_splitting_field cubic_irreducible.separable

instance : IsGalois K L := IsGalois.tower_top_of_isGalois ℚ K L

instance isCyclic_L : IsCyclic Gal(L/K) :=
  isCyclic_of_prime_card (p := 3) ((IsGalois.card_aut_eq_finrank K L).trans finrank_L)

instance : IsAbelianGalois K L := ⟨⟩

theorem gal_L_rat : Nonempty (Gal(L/ℚ) ≃* Equiv.Perm (Fin 3)) := by
  have : Fact ((cubic.map (algebraMap ℚ L)).Splits) := ⟨IsSplittingField.splits L cubic⟩
  let ρ := (Gal.galActionHom cubic L).comp (Gal.restrict cubic L)
  have hi : Function.Injective ρ := by
    intro σ τ h
    refine AlgEquiv.ext fun z => (AlgHom.mem_equalizer σ.toAlgHom τ.toAlgHom z).mp
      ((SetLike.ext_iff.mp ?_ z).mpr Algebra.mem_top)
    rw [eq_top_iff, ← IsSplittingField.adjoin_rootSet L cubic, Algebra.adjoin_le_iff]
    intro y hy
    let a : cubic.rootSet L := ⟨y, hy⟩
    exact (Gal.galActionHom_restrict cubic L σ a).symm.trans
      ((congrArg (fun f : Equiv.Perm (cubic.rootSet L) => (f a : L)) h).trans
        (Gal.galActionHom_restrict cubic L τ a))
  have hc : Fintype.card (cubic.rootSet L) = 3 :=
    (card_rootSet_eq_natDegree cubic_irreducible.separable (IsSplittingField.splits L cubic)).trans
      cubic_natDegree
  have hb : Function.Bijective ρ := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨hi, ?_⟩
    rw [Fintype.card_perm, hc, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank,
      finrank_L_rat]
    decide
  exact ⟨(MulEquiv.ofBijective ρ hb).trans (Fintype.equivFinOfCardEq hc).permCongrHom⟩

end TorsionFields.Five
