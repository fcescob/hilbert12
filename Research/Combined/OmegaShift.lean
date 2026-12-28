import Research.Combined.CMBase
import Research.Combined.LargeShift
import Research.Combined.NormalizeCurve

noncomputable section
namespace TorsionFields.Combined
open Hilbert12.CM

/-- The nonidentity terms of the coset trace are small whenever the kernel
coordinates are integral and the input reduces to the origin. -/
private lemma trace_shift {L M : PeriodPair} (hle : L.lattice ≤ M.lattice)
    (h₂ : IsAlgebraic ℚ L.g₂) (h₃ : IsAlgebraic ℚ L.g₃) :
    ∃ S : Finset ℂ, (∀ a ∈ S, IsAlgebraic ℚ a) ∧
      ∀ V : ValuationSubring ℂ, GoodCurve V L → (∀ a ∈ S, V.valuation a ≤ 1) →
        ∀ t : ℂ, t ∉ L.lattice → 1 < V.valuation (L.weierstrassP t) →
          V.valuation (M.weierstrassP t - L.weierstrassP t) < 1 := by
  classical
  let Q := M.lattice ⧸ periodSubgroup L M
  let _ : Finite Q := finite_periodQuotient L M hle
  let _ : Fintype Q := Fintype.ofFinite Q
  obtain ⟨u, h₀, hoff, e, he⟩ := exists_period_transversal L M hle
  refine ⟨(Finset.univ.erase (0 : Q)).image (fun i => L.weierstrassP (u i)), ?_, ?_⟩
  · intro a ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    have hu : u i ∈ M.lattice := by
      have hm : (e (i, 0) : ℂ) ∈ M.lattice := (e (i, 0)).2
      rw [he] at hm
      simpa using M.lattice.neg_mem hm
    let p : M.lattice := ⟨u i, hu⟩
    let π := QuotientAddGroup.mk' (periodSubgroup L M)
    have hz := card_nsmul_eq_zero' (x := π p)
    rw [← map_nsmul] at hz
    have hmem : Nat.card Q • u i ∈ L.lattice :=
      (QuotientAddGroup.eq_zero_iff (Nat.card Q • p)).mp hz
    rw [nsmul_eq_mul] at hmem
    exact algebraic_torsion h₂ h₃ _ _ Nat.card_pos hmem (hoff i (Finset.mem_erase.mp hi).1)
  · intro V hgood hS t ht hbig
    rw [weierstrassP_coset_trace L M u e he, ← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : Q)),
      h₀, add_zero, L.weierstrassP_zero, sub_zero, add_sub_cancel_right]
    apply V.valuation.map_sum_lt one_ne_zero
    intro i hi
    rw [add_comm t]
    exact hgood.shift_error (hoff i (Finset.mem_erase.mp hi).1) ht
      (hS _ (Finset.mem_image_of_mem _ hi)) hbig

/-- A unit endomorphism at a good place preserves reduction to the origin;
the leading multiplier on the `x`-coordinate is the inverse square. -/
lemma omega_shift {L : PeriodPair} (h₂ : IsAlgebraic ℚ L.g₂) (h₃ : IsAlgebraic ℚ L.g₃)
    {α : ℂ} (hα : α ≠ 0) (hm : ∀ z ∈ L.lattice, α * z ∈ L.lattice) :
    ∃ S : Finset ℂ, (∀ a ∈ S, IsAlgebraic ℚ a) ∧
      ∀ V : ValuationSubring ℂ, GoodCurve V L → V.valuation α = 1 →
        (∀ a ∈ S, V.valuation a ≤ 1) →
        ∀ t : ℂ, t ∉ L.lattice → 1 < V.valuation (L.weierstrassP t) →
          V.valuation (L.weierstrassP (α * t) / L.weierstrassP t - (α ^ 2)⁻¹) < 1 ∧
          L.weierstrassP (α * t) ≠ 0 ∧ 1 < V.valuation (L.weierstrassP (α * t)) := by
  let M := scalePeriodPair L α⁻¹ (inv_ne_zero hα)
  have hle : L.lattice ≤ M.lattice := by
    intro z hz
    change z ∈ ((scalePeriodPair L α⁻¹ (inv_ne_zero hα)).lattice : Set ℂ)
    rw [lattice_scalePeriodPair]
    exact ⟨α * z, hm z hz, inv_mul_cancel_left₀ hα z⟩
  obtain ⟨S, hS, htrace⟩ := trace_shift hle h₂ h₃
  refine ⟨S, hS, ?_⟩
  intro V hgood hunit hint t ht hbig
  have hscale : M.weierstrassP t = L.weierstrassP (α * t) * α ^ 2 := by
    have h := weierstrass_homothety (a := α⁻¹) (latticeScaleEquiv L α⁻¹ (inv_ne_zero hα))
      (fun _ => rfl) (α * t)
    rwa [inv_mul_cancel_left₀ hα, inv_pow, div_inv_eq_mul] at h
  have herr := (htrace V hgood hint t ht hbig).trans hbig
  have heq := V.valuation.map_add_eq_of_lt_right herr
  rw [sub_add_cancel, hscale, map_mul, map_pow, hunit, one_pow, mul_one] at heq
  have hbig' := hbig.trans_eq heq.symm
  refine ⟨?_, V.valuation.ne_zero_iff.mp (zero_le.trans_lt hbig').ne', hbig'⟩
  have hx := V.valuation.ne_zero_iff.mp (zero_le.trans_lt hbig).ne'
  have hratio : L.weierstrassP (α * t) / L.weierstrassP t - (α ^ 2)⁻¹ =
      (M.weierstrassP t - L.weierstrassP t) / L.weierstrassP t / α ^ 2 := by
    rw [hscale]
    field_simp
  rw [hratio, V.valuation.map_div, map_pow, hunit, one_pow, div_one, V.valuation.map_div]
  exact (div_lt_one₀ (zero_le.trans_lt hbig)).mpr herr

end TorsionFields.Combined
