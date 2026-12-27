import Universal.Continuation
import DivisionPoints.Supplement.Winding

/-! Section 7. A single loop realizes a finitely supported winding assignment at
all levels, including the zero windings outside its support. In the displacement
coordinate `w - 1`, the slopes are `c / (1 + c)` and the base point is zero. -/

noncomputable section
namespace TorsionFields
open DivisionPoints.Supplement.Winding
open scoped Classical

theorem finite_active (X : ℂ) (n : ℕ) : {c | Active X n c}.Finite := by
  let values := fun i : (Σ k : Fin (n + 1), Σ p : Block k.val, (ZMod p.m)ˣ) =>
    i.2.1.arg X i.2.2
  refine ((Set.finite_range values).insert (-2)).subset ?_
  rintro c (rfl | ⟨k, hk, p, v, rfl⟩)
  · exact Or.inl rfl
  · exact Or.inr ⟨⟨⟨k, Nat.lt_succ_of_le hk⟩, p, v⟩, rfl⟩

private def normalized (c : ℂ) := c / (1 + c)

private lemma normalized_eq_iff {a b : ℂ} (ha : 1 + a ≠ 0) (hb : 1 + b ≠ 0) :
    normalized a = normalized b ↔ a = b := by
  refine ⟨fun h => ?_, congrArg normalized⟩
  rw [normalized, normalized, div_eq_div_iff ha hb] at h
  linear_combination h

variable {X : ℂ}

private lemma slope_base_ne_zero (hx : ‖X‖ < 1) : ∀ i, 1 + slope X i ≠ 0
  | none => by norm_num [slope]
  | some ⟨_, p, v⟩ => p.radicand_ne_zero hx v

private def SmallSlopes (c : Label → ℂ) : Prop :=
  ∀ δ : ℝ, 0 < δ → {z | δ ≤ ‖z‖ ∧ z ∈ Set.range c}.Finite

private lemma small_normalized (hx : ‖X‖ < 1) : SmallSlopes (normalized ∘ slope X) := by
  intro δ hδ
  obtain ⟨n, hn⟩ := exists_nat_gt ((1 + δ) / δ)
  refine ((finite_active X n).image normalized).subset ?_
  rintro _ ⟨h, i, rfl⟩
  refine ⟨slope X i, ?_, rfl⟩
  rcases i with _ | ⟨k, p, v⟩
  · exact Or.inl rfl
  refine Or.inr ⟨k, ?_, p, v, rfl⟩
  have hk : (2 : ℝ) ≤ k := by exact_mod_cast p.lo.trans p.hi
  change δ ≤ ‖p.arg X v / (1 + p.arg X v)‖ at h
  rw [norm_div, le_div_iff₀ (norm_pos_iff.mpr (p.radicand_ne_zero hx v))] at h
  have ht := norm_sub_le (1 + p.arg X v) (p.arg X v)
  rw [add_sub_cancel_right, norm_one] at ht
  have ha : δ / (1 + δ) ≤ ‖p.arg X v‖ := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hb := ha.trans (norm_arg p hx v)
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm,
    ← le_div_iff₀ hδ] at hb
  have hc : (k : ℝ) ≤ 100 * (k : ℝ)^3 := by
    have hpow : (k : ℝ)^1 ≤ (k : ℝ)^3 := pow_le_pow_right₀ (by linarith) (by decide)
    rw [pow_one] at hpow
    linarith
  exact_mod_cast (hc.trans hb).trans hn.le

/- The radius and retraced joining path arguments below are adapted from
`SignedRay.GlobalLoops.radius` and `SignedRay.GlobalLoops.single` in
`signed_ray_class_fields`, using only `DivisionPoints.Supplement.Winding`. -/
private lemma global_radius {c : Label → ℂ} (hc : SmallSlopes c) (v : ℂ) :
    ∃ r : ℝ, 0 < r ∧ ∀ j, c j ≠ v → r * ‖c j‖ < ‖1 + -v⁻¹ * c j‖ := by
  let δ : ℝ := 1 / (1 + ‖-v⁻¹‖)
  let T := {z | δ ≤ ‖z‖ ∧ z ∈ Set.range c}
  let : Finite T := hc δ (by unfold δ; positivity)
  obtain ⟨r, hr, e⟩ := exists_radius (fun t : T => (t.val : ℂ)) v
  refine ⟨min r 1, lt_min hr one_pos, fun j hj => ?_⟩
  rcases le_or_gt δ ‖c j‖ with h | h
  · exact (mul_le_mul_of_nonneg_right (min_le_left r 1) (norm_nonneg _)).trans_lt
      (e ⟨c j, h, j, rfl⟩ hj)
  have h' := (lt_div_iff₀ (by positivity : 0 < 1 + ‖-v⁻¹‖)).mp h
  have he := norm_sub_le (1 + -v⁻¹ * c j) (-v⁻¹ * c j)
  rw [add_sub_cancel_right, norm_one, norm_mul] at he
  have hh := mul_le_mul_of_nonneg_right (min_le_right r (1 : ℝ)) (norm_nonneg (c j))
  nlinarith

private lemma single_winding {c : Label → ℂ} (hc : SmallSlopes c) {v : ℂ} (hv : v ≠ 0) :
    (fun j => if c j = v then (1 : ℤ) else 0) ∈ windGroup c := by
  obtain ⟨r, hr, hr'⟩ := global_radius hc v
  let sc := circleLoop c hv hr hr'
  let β := PathConnectedSpace.somePath (base c)
    (⟨circlePt (-v⁻¹) r 0, circlePt_mem c hv hr hr' 0⟩ : Punct c)
  refine ⟨β.trans (sc.trans β.symm), fun j => ?_⟩
  apply wind_eq_of_incr
  have e : factorPath c (β.trans (sc.trans β.symm)) j =
      (factorPath c β j).trans ((factorPath c sc j).trans (factorPath c β j).symm) := by
    unfold factorPath
    rw [Path.map_trans, Path.map_trans, Path.map_symm]
  rw [e, incr_trans, incr_trans, incr_symm, incr_circleLoop]
  ring

/-- The sum runs over original slope values, not labels: equal slopes at different
orders receive just one winding, and every other puncture has winding zero. -/
private lemma prescribed_windings (hx : ‖X‖ < 1) {D : ℂ → ℤ}
    (hD : (Function.support D).Finite) (h0 : D 0 = 0) :
    (fun i => D (slope X i)) ∈ windGroup (normalized ∘ slope X) := by
  let s := hD.toFinset.filter (· ∈ Set.range (slope X))
  let a := fun (v : ℂ) (i : Label) => if slope X i = v then (1 : ℤ) else 0
  have ha : ∀ v ∈ s, a v ∈ windGroup (normalized ∘ slope X) := by
    intro v hv
    obtain ⟨hs, i, rfl⟩ := Finset.mem_filter.mp hv
    have hi : slope X i ≠ 0 := fun he => (hD.mem_toFinset.mp hs) (he ▸ h0)
    have hn : normalized (slope X i) ≠ 0 := div_ne_zero hi (slope_base_ne_zero hx i)
    have he (j : Label) := normalized_eq_iff (slope_base_ne_zero hx j) (slope_base_ne_zero hx i)
    simpa only [Function.comp_apply, he] using single_winding (small_normalized hx) hn
  have hsum : (∑ v ∈ s, D v • a v) ∈ windGroup (normalized ∘ slope X) :=
    AddSubgroup.sum_mem _ fun v hv => AddSubgroup.zsmul_mem _ (ha v hv) _
  convert hsum using 1
  funext i
  rw [Finset.sum_apply]
  simp only [a, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
  simp [s, Function.mem_support]

theorem exists_winds (hx : ‖X‖ < 1) {D : ℂ → ℤ}
    (hD : (Function.support D).Finite) (h0 : D 0 = 0) :
    ∃ γ : Path (1 : ℂ) 1, Winds X γ D := by
  let c := normalized ∘ slope X
  obtain ⟨β, hβ⟩ := prescribed_windings hx hD h0
  let γ : Path (1 : ℂ) 1 :=
    ⟨⟨fun t => 1 + (β t : ℂ), continuous_const.add (continuous_subtype_val.comp β.continuous)⟩,
      by simp, by simp⟩
  refine ⟨γ, fun i => ⟨logFactor c β i, logFactor_zero_base c β i, ?_, fun t => ?_⟩⟩
  · rw [logFactor_one_loop, hβ i]
  · rw [exp_logFactor]
    change 1 + (β t : ℂ) * (slope X i / (1 + slope X i)) =
      (1 + (1 + (β t : ℂ)) * slope X i) / (1 + slope X i)
    have := slope_base_ne_zero hx i
    field_simp
    ring

end TorsionFields
