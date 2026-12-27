import Universal.Forms

noncomputable section
open Complex
namespace TorsionFields

theorem isOpen_slit : IsOpen slit :=
  (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_slitPlane.preimage (show Continuous (fun w : ℂ => -I * (1 - 2*w)) by fun_prop))

theorem isOpen_domain : IsOpen domain :=
  (isOpen_lt continuous_fst.norm continuous_const).inter
    ((isOpen_ne_fun continuous_snd.fst continuous_const).inter
      (isOpen_slit.preimage continuous_snd.snd))

theorem zero_mem_slit : (0 : ℂ) ∈ slit := by
  norm_num [slit, mem_slitPlane_iff]

theorem one_mem_slit : (1 : ℂ) ∈ slit := by
  norm_num [slit, mem_slitPlane_iff]

/-- The lower detour, with edges traversed in the prescribed order. -/
def slitPath : Path (0 : ℂ) 1 :=
  ((Path.segment 0 (-I)).trans (Path.segment (-I) (1 - I))).trans (Path.segment (1 - I) 1)

private lemma rectangle_mem {w : ℂ} (hr : 0 ≤ w.re) (hr' : w.re ≤ 1) (hi : -1 ≤ w.im)
    (hi' : w.im ≤ 0) (h : w.im < 0 ∨ w.re = 0 ∨ w.re = 1) : w ∈ slit := by
  refine ⟨?_, mem_slitPlane_iff.mpr ?_⟩
  · have := sq_norm_sub_sq_re w
    nlinarith [mul_nonneg hr (sub_nonneg.mpr hr'), mul_nonneg (sub_nonneg.mpr hi) (neg_nonneg.mpr hi')]
  · norm_num
    rcases h with h | h | h
    · left; linarith
    · right; linarith
    · right; linarith

theorem slitPath_range : Set.range slitPath ⊆ slit := by
  simp only [slitPath, Path.trans_range, Path.range_segment, Set.union_subset_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> rintro _ ⟨a, b, ha, hb, hab, rfl⟩ <;>
    apply rectangle_mem <;> norm_num [Complex.real_smul] <;> first | linarith | left; linarith | right; right; linarith

theorem analyticAt_bit {w : ℂ} (hw : w ∈ slit) : AnalyticAt ℂ bit w := by
  have h : AnalyticAt ℂ (fun w : ℂ => -I * (1 - 2*w)) w :=
    analyticAt_const.mul (analyticAt_const.sub (analyticAt_const.mul analyticAt_id))
  exact ((h.clog hw.2).add analyticAt_const).div_const.cexp

theorem bit_sq {w : ℂ} (hw : w ∈ slit) : bit w ^ 2 = 1 - 2*w := by
  rw [bit, sq, ← exp_add, add_halves, exp_add, exp_log (slitPlane_ne_zero hw.2),
    show I * (Real.pi : ℂ) / 2 = log I by rw [log_I]; ring,
    exp_log I_ne_zero]
  rw [mul_right_comm, neg_mul, I_mul_I, neg_neg, one_mul]

theorem norm_bit_le {w : ℂ} (hw : w ∈ slit) : ‖bit w‖ ≤ 3 := by
  have h := norm_sub_le (1 : ℂ) (2*w)
  rw [← bit_sq hw, norm_pow, norm_mul, norm_one] at h
  norm_num at h
  nlinarith [hw.1]

end TorsionFields
