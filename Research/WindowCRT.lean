import Research.Frequencies

noncomputable section
namespace TorsionFields.RayWave.Code
open scoped Classical Packet
open Finset Filter Topology

private theorem residue_density {m : ℕ} [NeZero m] {R : Type} [Ring R]
    (e : ZMod m ≃+* R) (a : R) :
    HasDensity (fun n => (n : R) = a) (1 / (m : ℝ)) := by
  -- Translate (0,N] to [0,N) before counting the residue class.
  let v := (e.symm a - 1).val
  have shift (n : ℕ) : n ≡ v [MOD m] ↔ ((n + 1 : ℕ) : R) = a := by
    dsimp [v]
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, eq_sub_iff_add_eq,
      ← e.injective.eq_iff, map_add, map_natCast, map_one, e.apply_symm_apply, Nat.cast_add_one]
  have count (N : ℕ) : proportion (fun n => (n : R) = a) N =
      (Nat.count (· ≡ v [MOD m]) N : ℝ) / N := by
    unfold proportion
    congr 2
    rw [Nat.count_eq_card_filter_range]
    symm
    refine card_bij (fun n _ => n + 1) ?_ (fun _ _ _ _ => Nat.succ.inj) ?_
    · intro n hn
      obtain ⟨hl, ha⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.succ_pos _, mem_range.mp hl⟩, (shift n).mp ha⟩
    · rintro (_ | n) hn
      · simp at hn
      obtain ⟨hl, ha⟩ := mem_filter.mp hn
      exact ⟨n, mem_filter.mpr ⟨mem_range.mpr (mem_Ioc.mp hl).2, (shift n).mpr ha⟩, rfl⟩
  have hdiv : Tendsto (fun N : ℕ => ((N / m : ℕ) : ℝ) / N) atTop (𝓝 (1 / (m : ℝ))) := by
    simpa only [Function.comp_def, one_div, inv_mul_eq_div, Nat.floor_div_eq_div] using
      (tendsto_nat_floor_mul_div_atTop (show 0 ≤ 1 / (m : ℝ) by positivity)).comp
        tendsto_natCast_atTop_atTop
  have herr : Tendsto (fun N : ℕ => ((if v % m < N % m then 1 else 0 : ℕ) : ℝ) / N)
      atTop (𝓝 0) := by
    refine tendsto_bdd_div_atTop_nhds_zero (b := 0) (B := 1)
      (.of_forall fun _ => by positivity) (.of_forall fun _ => ?_) tendsto_natCast_atTop_atTop
    split <;> simp
  rw [HasDensity, funext count]
  simpa only [Nat.count_modEq_card _ (NeZero.pos m), Nat.cast_add, add_div, add_zero]
    using hdiv.add herr

theorem window_density (C : Code) (k : ℕ) (P : C.Window k → Prop) :
    HasDensity (fun n => P (n : C.Window k)) (C.law k P) := by
  let d (i : Fin k) := C.prime i.val ^ 2
  let m := ∏ i, d i
  have : NeZero m := ⟨prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (C.isPrime i.val).ne_zero⟩
  let e : ZMod m ≃+* C.Window k := ZMod.prodEquivPi d fun i j hij =>
    Nat.Coprime.pow 2 2 ((Nat.coprime_primes (C.isPrime i.val) (C.isPrime j.val)).mpr
      (C.distinct.ne (Fin.val_injective.ne hij)))
  have h := tendsto_finsetSum (univ.filter P)
    (f := fun a => proportion (fun n => (n : C.Window k) = a))
    (a := fun _ => 1 / (m : ℝ)) (fun a _ => residue_density e a)
  rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one] at h
  rw [HasDensity, law, ← Fintype.card_congr e.toEquiv, ZMod.card]
  refine h.congr fun N => ?_
  simp only [proportion, ← Finset.sum_div, ← Nat.cast_sum]
  congr 2
  let : DecidableEq (C.Window k) := fun _ _ => Classical.propDecidable _
  simpa only [mem_filter, mem_univ, true_and] using
    sum_card_fiberwise_eq_card_filter (Ioc 0 N) (univ.filter P) (fun n : ℕ => (n : C.Window k))

theorem law_equiv (C : Code) (k : ℕ) (P Q : C.Window k → Prop)
    (e : C.Window k ≃ C.Window k) (h : ∀ a, P a ↔ Q (e a)) : C.law k P = C.law k Q := by
  have hc : (univ.filter P).card = (univ.filter Q).card :=
    card_equiv e fun a => by simpa only [mem_filter, mem_univ, true_and] using h a
  rw [law, law, hc]

end TorsionFields.RayWave.Code
