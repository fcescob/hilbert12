import Research.Frequencies

noncomputable section
namespace TorsionFields.RayWave.Code
open scoped Classical Packet
open Finset Filter Topology
variable (C : Code)

/-- Fix the initial coordinates and exclude all multiples of the prime thereafter. -/
private def atomSlice (m n i : ℕ) : Finset (ZMod (C.prime i ^ 2)) :=
  if i < m then {↑n} else
    univ \ (range (C.prime i)).image (fun j => ↑(C.prime i * j))

private def atomFraction (m n i : ℕ) : ℝ :=
  ((C.atomSlice m n i).card : ℝ) / (C.prime i : ℝ) ^ 2

private lemma atomFraction_tail (m n i : ℕ) (hi : m ≤ i) :
    1 - (C.prime i : ℝ)⁻¹ ≤ C.atomFraction m n i := by
  let E : Finset (ZMod (C.prime i ^ 2)) :=
    (range (C.prime i)).image (fun j => ↑(C.prime i * j))
  have he : (E.card : ℝ) ≤ C.prime i := by
    exact_mod_cast (show E.card ≤ C.prime i from card_image_le.trans (card_range _).le)
  have hc : ((univ \ E).card : ℝ) + E.card = (C.prime i : ℝ) ^ 2 := by
    have h := card_sdiff_add_card_eq_card (subset_univ E)
    rw [card_univ,ZMod.card] at h
    exact_mod_cast h
  have hp : 0 < (C.prime i : ℝ) := by exact_mod_cast (C.isPrime i).pos
  rw [atomFraction,atomSlice,ite_eq_right (not_lt.mpr hi),le_div_iff₀ (by positivity),
    sub_mul,one_mul,sq,← mul_assoc,inv_mul_cancel₀ hp.ne',one_mul]
  change _ ≤ ((univ \ E).card : ℝ)
  linarith

private lemma atomFraction_prod_le (m n k : ℕ) (hm : C.factors n ⊆ range m) :
    (∏ i ∈ range k, C.atomFraction m n i) ≤ C.law k (fun a =>
      ∀ i : Fin k, ∀ z : (C.packet i.val).Tag,
        (a i = ↑(C.residue i.val z)) ↔ C.Hit n i.val z) := by
  let s := fun i : Fin k => C.atomSlice m n i.val
  rw [← Fin.prod_univ_eq_prod_range,law]
  simp only [atomFraction,prod_div_distrib,Window,Fintype.card_pi,ZMod.card,
    Nat.cast_prod,Nat.cast_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← Nat.cast_prod,Nat.cast_le,← Fintype.card_piFinset s]
  apply card_le_card
  intro a ha
  refine (@mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr
    ⟨mem_univ _,fun i z => ?_⟩
  have hi : a i ∈ C.atomSlice m n i.val := Fintype.mem_piFinset.mp ha i
  unfold atomSlice at hi
  split at hi
  · rw [mem_singleton.mp hi,ZMod.natCast_eq_natCast_iff]
    rfl
  · rename_i h
    refine iff_of_false (fun he => (mem_sdiff.mp hi).2 ?_)
      (fun hh => h (mem_range.mp (hm (C.hit_mem hh))))
    exact mem_image.mpr ⟨_,mem_range.mpr (ZMod.val_lt (C.encode i z).val),he.symm⟩

private lemma inv_prime_le_one (i : ℕ) : (C.prime i : ℝ)⁻¹ ≤ 1 :=
  (inv_lt_one_of_one_lt₀ (by exact_mod_cast (C.isPrime i).one_lt)).le

private lemma one_sub_sum_inv_le_prod (s : Finset ℕ) :
    1 - (∑ i ∈ s, (C.prime i : ℝ)⁻¹) ≤ ∏ i ∈ s, (1 - (C.prime i : ℝ)⁻¹) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi,prod_insert hi]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (C.inv_prime_le_one i)))
    have h : 0 ≤ (C.prime i : ℝ)⁻¹ * ∑ j ∈ s, (C.prime j : ℝ)⁻¹ := by positivity
    linarith

theorem window_atom_bound (hs : C.Sparse) (n : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k in atTop, δ ≤ C.law k (fun a =>
      ∀ i : Fin k, ∀ z : (C.packet i.val).Tag,
        (a i = ↑(C.residue i.val z)) ↔ C.Hit n i.val z) := by
  unfold Sparse at hs
  let f := fun i => (C.prime i : ℝ)⁻¹
  have hsum : ∀ᶠ m in atTop, (∑' i, f i) - 1/2 < ∑ i ∈ range m, f i :=
    hs.hasSum.tendsto_sum_nat.eventually (lt_mem_nhds (sub_lt_self _ (by norm_num)))
  obtain ⟨m,hm,hf⟩ := (hsum.and (tendsto_finset_range.eventually
    (eventually_ge_atTop (C.factors n)))).exists
  have hp : 0 < ∏ i ∈ range m, C.atomFraction m n i := by
    apply prod_pos
    intro i hi
    rw [atomFraction,atomSlice,ite_eq_left (mem_range.mp hi),card_singleton]
    have h := (C.isPrime i).pos
    positivity
  refine ⟨(∏ i ∈ range m, C.atomFraction m n i) * (1/2),mul_pos hp (by norm_num),?_⟩
  filter_upwards [eventually_ge_atTop m] with k hk
  refine le_trans ?_ (C.atomFraction_prod_le m n k hf)
  rw [← prod_range_mul_prod_Ico _ hk]
  apply mul_le_mul_of_nonneg_left _ hp.le
  have htotal : (∑ i ∈ range k, f i) ≤ ∑' i, f i :=
    hs.sum_le_tsum _ (fun _ _ => by positivity)
  rw [← sum_range_add_sum_Ico f hk] at htotal
  calc
    (1 : ℝ)/2 ≤ 1 - ∑ i ∈ Ico m k, f i := by linarith
    _ ≤ ∏ i ∈ Ico m k, (1 - f i) := C.one_sub_sum_inv_le_prod _
    _ ≤ ∏ i ∈ Ico m k, C.atomFraction m n i :=
      prod_le_prod₀ (fun i _ => sub_nonneg.mpr (C.inv_prime_le_one i))
        (fun i hi => C.atomFraction_tail m n i (mem_Ico.mp hi).1)

end TorsionFields.RayWave.Code
