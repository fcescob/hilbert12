import Universal.ActualTrace
import Universal.TotalNormal
import Universal.Tower
import Universal.LargeSpectrum

/-! From a level covering the target to an actual completely normal trace.
The large-order estimate uses the finite truncation itself. -/

noncomputable section
namespace TorsionFields
open IntermediateField Finset Filter
open scoped Classical

lemma unit_exponent {n : ℕ} [NeZero n] {q : ℂ} (hq : IsPrimitiveRoot q n) :
    ∃ u : (ZMod n)ˣ, q = principal n ^ u.val.val := by
  obtain ⟨j,hj,h⟩ := (principal_primitive n).eq_pow_of_pow_eq_one hq.pow_eq_one
  have hc := ((principal_primitive n).pow_iff_coprime (NeZero.pos n) j).mp (h.symm ▸ hq)
  exact ⟨ZMod.unitOfCoprime j hc, by rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt hj, h]⟩

/-- The order inequality in the paper already places the covering level inside
the truncation, even for the trivial target. -/
theorem threshold_le {J D n : ℕ} (hJ : 2 ≤ J) (hD : 0 < D)
    (hn : (12 * (D : ℝ) / margin J)^4 < n) : J ≤ n := by
  have hd : d J ≤ 1 := by
    have h : (1:ℝ) ≤ (Nat.factorial (2 * J^2) : ℝ) := by exact_mod_cast Nat.factorial_pos _
    exact div_le_self (by norm_num) h
  have hm := margin_pos hJ
  have hcard : (1:ℝ) ≤ Fintype.card (Block J) := by exact_mod_cast card_pos hJ
  have hj : (1:ℝ) ≤ J := by exact_mod_cast (by omega : 1 ≤ J)
  have hbase : (J:ℝ) ≤ J * (Fintype.card (Block J) : ℝ) := le_mul_of_one_le_right (by positivity) hcard
  have hden : (J:ℝ) ≤ 2 * ((J:ℝ) * Fintype.card (Block J)) ^ J := by
    have hp := pow_le_pow_right₀ (hj.trans hbase) (show 1 ≤ J by omega)
    rw [pow_one] at hp
    linarith
  have hmul : (J:ℝ) * margin J ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hden hm.le
    apply h.trans
    rw [margin,mul_div_cancel₀ _ (by positivity)]
    exact hd
  have hbound : (J:ℝ) ≤ 12 * (D:ℝ) / margin J := by
    rw [le_div_iff₀ hm]
    exact hmul.trans (by linarith [show (1:ℝ) ≤ D by exact_mod_cast hD])
  have hp := pow_le_pow_right₀ (hj.trans hbound) (show 1 ≤ 4 by decide)
  rw [pow_one] at hp
  exact_mod_cast (hbound.trans (hp.trans hn.le))

variable {K : Type} [Field K] [Algebra K ℂ] {L : IntermediateField K ℂ}
    [FiniteDimensional K L] [IsAbelianGalois K L] {x : K} {J n : ℕ} {z : ℂ}

theorem traceConclusion_of_positive (hz : IsAlgebraic K z)
    (hc : ∀ σ τ : Gal(ℂ/K), σ (τ z) = τ (σ z)) (hp : Positive (projected L z)) :
    TraceConclusion L z := by
  refine ⟨?_,hp.completelyNormal,hp.adjoin_projected⟩
  have he : K⟮(tracePoint L z : ℂ)⟯ = L := hp.adjoin_projected 1
  exact he ▸ (IntermediateField.adjoin_le_iff.mpr
    (Set.singleton_subset_iff.mpr (tracePoint_mem_adjoin L hz hc)))

theorem mean_trace (hx : ‖algebraMap K ℂ x‖ < 1) (hJ : 2 ≤ J) (hc : Covered x L J)
    [NeZero n] (hn : J ≤ n) : TraceConclusion L (primitiveMean (algebraMap K ℂ x) n) := by
  obtain ⟨R,_,_,⟨M⟩⟩ := exists_model x hx L n
  have ha := isAlgebraic_primitiveMean n x hx
  refine traceConclusion_of_positive ha (commute_primitiveMean n x hx) ?_
  intro χ
  rw [M.coeff_projected ha (M.map_primitiveMean hx)]
  exact M.coeff_avg_pos_of_occurs hx χ ⟨J,hJ,hn,hc χ⟩

variable [NumberField K]

def threshold (K : Type) [Field K] [NumberField K] (J : ℕ) : ℝ :=
  (12 * (Module.finrank ℚ K : ℝ) / margin J)^4

theorem single_trace (hx : ‖algebraMap K ℂ x‖ < 1) (hJ : 2 ≤ J) (hc : Covered x L J)
    (hn : threshold K J < n) {q : ℂ} (hq : IsPrimitiveRoot q n) :
    TraceConclusion L (F (algebraMap K ℂ x) q) := by
  have hi := Module.finrank_pos (R := ℚ) (M := K)
  have hjn := threshold_le hJ hi hn
  have : NeZero n := ⟨by omega⟩
  obtain ⟨R,_,_,⟨M⟩⟩ := exists_model x hx L n
  obtain ⟨u,rfl⟩ := unit_exponent hq
  have ht := principal_pow_torsion n u.val.val
  have ha := isAlgebraic_F x hx ht
  refine traceConclusion_of_positive ha (commute_F x hx ht) ?_
  intro χ
  rw [M.coeff_projected ha (f := M.eval u) (fun σ => M.map_F hx σ u)]
  exact M.large_coeff_pos hx hJ hjn hc hi M.power_index_le hn u χ

end TorsionFields
