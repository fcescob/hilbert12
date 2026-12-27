import Universal.Prime.Basic

noncomputable section
namespace TorsionFields.PrimeEstimate
open MeasureTheory Set FourierTransform

namespace Transforms
variable {f g : ℝ → ℂ} {s v w : ℂ}

theorem add (hf : Transforms f s v) (hg : Transforms g s w) :
    Transforms (fun t => f t + g t) s (v + w) := by
  simp only [Transforms, mul_add]
  exact ⟨hf.1.add hg.1, by rw [integral_add hf.1 hg.1, hf.2, hg.2]⟩

theorem sub (hf : Transforms f s v) (hg : Transforms g s w) :
    Transforms (fun t => f t - g t) s (v - w) := by
  simp only [Transforms, mul_sub]
  exact ⟨hf.1.sub hg.1, by rw [integral_sub hf.1 hg.1, hf.2, hg.2]⟩

theorem const_mul (hf : Transforms f s v) (c : ℂ) :
    Transforms (fun t => c * f t) s (c * v) := by
  simp only [Transforms, mul_left_comm _ c]
  exact ⟨hf.1.integrable.const_mul c, by rw [integral_const_mul, hf.2]⟩

/-- The Laplace transform on the line `re s = 2` determines a continuous function
on the positive half-line vanishing at the origin. -/
theorem unique (hf : ContinuousOn f (Ici 0)) (hg : ContinuousOn g (Ici 0))
    (hf0 : f 0 = 0) (hg0 : g 0 = 0)
    (h : ∀ s : ℂ, s.re = 2 → ∃ v : ℂ, Transforms f s v ∧ Transforms g s v) :
    EqOn f g (Ici 0) := by
  have hz (s : ℂ) (hs : s.re = 2) : Transforms (fun t => f t - g t) s 0 := by
    obtain ⟨v, hfv, hgv⟩ := h s hs
    simpa only [sub_self] using hfv.sub hgv
  let u := (Ioi 0).indicator (fun t : ℝ => Complex.exp (-(2 : ℂ) * t) * (f t - g t))
  have hu : Continuous u := by
    apply continuous_indicator
    · simp [hf0, hg0]
    · rw [closure_Ioi]
      exact ContinuousOn.mul (by fun_prop) (hf.sub hg)
  have hi : Integrable u := (hz 2 (by simp)).1.integrable_indicator measurableSet_Ioi
  have hF : 𝓕 u = 0 := by
    funext ξ
    let z : ℂ := 2 + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I
    have hz' := hz z (by simp [z])
    rw [Real.fourier_real_eq_integral_exp_smul, Pi.zero_apply, ← hz'.2,
      ← integral_indicator measurableSet_Ioi]
    congr 1
    funext t
    simp only [u, indicator_mul_right, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
    congr 2
    unfold z
    push_cast
    ring
  have hinv := hu.fourierInv_fourier_eq hi (by rw [hF]; exact integrable_zero _ _ _)
  intro t ht
  rcases (mem_Ici.mp ht).eq_or_lt with rfl | ht
  · exact hf0.trans hg0.symm
  have ht' := congrFun hinv.symm t
  simp only [u, indicator_of_mem (mem_Ioi.mpr ht), hF, Real.fourierInv_eq, Pi.zero_apply,
    smul_zero, integral_zero] at ht'
  exact sub_eq_zero.mp ((mul_eq_zero.mp ht').resolve_left (Complex.exp_ne_zero _))

end Transforms
end TorsionFields.PrimeEstimate
