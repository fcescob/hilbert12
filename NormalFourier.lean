module

public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.Basic.Complex.BigOperators

/-! # Normality from a positive finite character expansion

The resolvent of a fibre mean selects precisely the summands with the prescribed
pulled-back character. Repetitions are allowed: their coefficients lie in one
open half-plane, so they cannot sum to zero. Double duality then detects every
linear relation among translates.
-/

@[expose] public noncomputable section

namespace Hilbert12

open scoped Classical

variable {R G ι : Type*} [CommGroup R] [CommGroup G]

/-- The additive notation used by Mathlib's finite Pontryagin duality. -/
private def asAddChar : (G →* ℂ) ≃ AddChar (Additive G) ℂ :=
  (AddChar.toMonoidHomEquiv (A := Additive G) (M := ℂ)).symm

variable [Fintype R] [Fintype G]

/-- The ordinary fibre mean for a quotient map. For a general homomorphism
this gives the same mean on its image and zero elsewhere. -/
def fibreMean (π : R →* G) (f : R → ℂ) (g : G) : ℂ :=
  (Nat.card π.ker : ℂ)⁻¹ * ∑ r, if π r = g then f r else 0

/-- The unnormalized Fourier coefficient, with the inverse in the character. -/
def resolvent (h : G → ℂ) (ψ : G →* ℂ) : ℂ := ∑ a, h a * ψ a⁻¹

private theorem character_orthogonality (χ ψ : R →* ℂ) :
    ∑ r, χ r * ψ r⁻¹ = if χ = ψ then (Fintype.card R : ℂ) else 0 := by
  trans ∑ a : Additive R, (asAddChar χ - asAddChar ψ) a
  · exact Fintype.sum_equiv Additive.ofMul _ _ fun _ ↦ rfl
  rw [AddChar.sum_eq_ite]
  simp only [sub_eq_zero, asAddChar.injective.eq_iff, Fintype.card_additive]

theorem resolvent_fibreMean (π : R →* G) (f : R → ℂ) (ψ : G →* ℂ) :
    resolvent (fibreMean π f) ψ = (Nat.card π.ker : ℂ)⁻¹ * resolvent f (ψ.comp π) := by
  simp only [resolvent, fibreMean, mul_assoc, ← Finset.mul_sum]
  congr 1
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

variable [Fintype ι] {π : R →* G} {χ : ι → R →* ℂ} {c : ι → ℂ} {f : R → ℂ}

/-- Group repeated characters before testing for cancellation. -/
theorem resolvent_expansion (hf : ∀ r, f r = ∑ i, c i * χ i r) (ψ : R →* ℂ) :
    resolvent f ψ = (∑ i with χ i = ψ, c i) * Fintype.card R := by
  simp_rw [resolvent, hf, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.mul_sum, character_orthogonality]
  simp [mul_ite]

/-- One occurrence suffices even when other terms share its character. -/
theorem resolvent_fibreMean_ne_zero (hf : ∀ r, f r = ∑ i, c i * χ i r)
    (hc : ∀ i, 0 < (c i).re + (c i).im) (ψ : G →* ℂ)
    (hψ : ∃ i, χ i = ψ.comp π) : resolvent (fibreMean π f) ψ ≠ 0 := by
  rw [resolvent_fibreMean, resolvent_expansion hf]
  have hk : (Nat.card π.ker : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  refine mul_ne_zero (inv_ne_zero hk) (mul_ne_zero ?_ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
  let s := Finset.univ.filter fun i ↦ χ i = ψ.comp π
  obtain ⟨i, hi⟩ := hψ
  have hs : s.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have hpos : 0 < (∑ j ∈ s, c j).re + (∑ j ∈ s, c j).im := by
    rw [Complex.re_sum, Complex.im_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_pos (fun j _ ↦ hc j) hs
  change ∑ j ∈ s, c j ≠ 0
  intro hzero
  simp [hzero] at hpos

private theorem resolvent_translate (h : G → ℂ) (ψ : G →* ℂ) (g : G) :
    resolvent (fun a ↦ h (a * g)) ψ = ψ g * resolvent h ψ := by
  unfold resolvent
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun a ↦ ?_
  change h (a * g) * ψ a⁻¹ = ψ g * (h (a * g) * ψ (a * g)⁻¹)
  rw [mul_left_comm (ψ g), ← map_mul, mul_inv_rev, mul_inv_cancel_left]

/-- Positivity identifies the stabilizer even when the characters in the
expansion are repeated and do not exhaust the dual group. -/
theorem stabilizer_expansion (hf : ∀ r, f r = ∑ i, c i * χ i r)
    (hc : ∀ i, 0 < (c i).re + (c i).im) (a : R) :
    (∀ g, f (g * a) = f g) ↔ ∀ i, χ i a = 1 := by
  constructor
  · intro he i
    have hn := resolvent_fibreMean_ne_zero (π := MonoidHom.id R) hf hc (χ i)
      ⟨i, by ext; rfl⟩
    rw [resolvent_fibreMean] at hn
    have hne : resolvent f (χ i) ≠ 0 := (mul_ne_zero_iff.mp hn).2
    apply mul_right_cancel₀ hne
    rw [← resolvent_translate, one_mul, funext he]
  · intro h g
    simp only [hf, map_mul, h, mul_one]

/-- Every relation between the columns gives a relation between the evaluation
characters on the dual group. Double-dual injectivity makes these distinct. -/
theorem linearIndependent_translates {h : G → ℂ} (hne : ∀ ψ, resolvent h ψ ≠ 0) :
    LinearIndependent ℂ (fun g a : G ↦ h (a * g)) := by
  refine Fintype.linearIndependent_iff.mpr fun b hb ↦ ?_
  have hb' (a : G) : ∑ g, b g * h (a * g) = 0 := by
    simpa only [Fintype.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun hb a
  have hsum (ψ : G →* ℂ) : ∑ g, b g * ψ g = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_right (hne ψ)
    calc
      (∑ g, b g * ψ g) * resolvent h ψ = ∑ g, b g * resolvent (fun a ↦ h (a * g)) ψ := by
        simp_rw [Finset.sum_mul, mul_assoc, resolvent_translate]
      _ = 0 := by
        simp only [resolvent, Finset.mul_sum, ← mul_assoc]
        rw [Finset.sum_comm]
        simp_rw [← Finset.sum_mul, hb', zero_mul, Finset.sum_const_zero]
  have hdual := (AddChar.linearIndependent (AddChar (Additive G) ℂ) ℂ).comp
    (fun g : G ↦ AddChar.doubleDualEmb (Additive.ofMul g))
    (AddChar.doubleDualEmb_injective.comp Additive.ofMul.injective)
  refine Fintype.linearIndependent_iff.mp hdual b ?_
  funext ψ
  simp only [Fintype.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Function.comp_apply,
    AddChar.doubleDualEmb_apply]
  exact hsum (asAddChar.symm ψ)

/-- The columns of the matrix `(h (a * g))` are independent for `h = fibreMean π f`.
Surjectivity of `π` is not needed when empty fibres are assigned zero. -/
theorem linearIndependent_fibreMean (hf : ∀ r, f r = ∑ i, c i * χ i r)
    (hc : ∀ i, 0 < (c i).re + (c i).im)
    (hχ : ∀ ψ : G →* ℂ, ∃ i, χ i = ψ.comp π) :
    LinearIndependent ℂ (fun g a : G ↦ fibreMean π f (a * g)) :=
  linearIndependent_translates fun ψ ↦ resolvent_fibreMean_ne_zero hf hc ψ (hχ ψ)

/-- If the means are the embedded orbit of `x`, applying each automorphism to
one `K`-relation produces all rows of a complex column relation. Thus both the
orbit in `L` and its values in `ℂ` are independent over `K`. -/
theorem linearIndependent_fibreMean_orbit (hf : ∀ r, f r = ∑ i, c i * χ i r)
    (hc : ∀ i, 0 < (c i).re + (c i).im)
    (hχ : ∀ ψ : G →* ℂ, ∃ i, χ i = ψ.comp π)
    {K L : Type*} [Field K] [Field L] [Algebra K L] [Algebra K ℂ]
    (j : L →ₐ[K] ℂ) (σ : G →* (L ≃ₐ[K] L)) (x : L)
    (horbit : ∀ g, j (σ g x) = fibreMean π f g) :
    LinearIndependent K (fun g ↦ σ g x) ∧ LinearIndependent K (fibreMean π f) := by
  have hcols := linearIndependent_fibreMean hf hc hχ
  have hL : LinearIndependent K (fun g ↦ σ g x) := by
    refine Fintype.linearIndependent_iff.mpr fun b hb g ↦ (algebraMap K ℂ).injective ?_
    rw [map_zero]
    refine Fintype.linearIndependent_iff.mp hcols (fun g ↦ algebraMap K ℂ (b g)) ?_ g
    funext a
    have hs : ∑ g, b g • fibreMean π f (a * g) = 0 := by
      simpa only [← horbit, map_mul, AlgEquiv.mul_apply, map_sum, map_smul, map_zero] using
        congrArg (fun y ↦ j (σ a y)) hb
    simp only [Algebra.smul_def] at hs
    simpa only [Fintype.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] using hs
  refine ⟨hL, ?_⟩
  simpa only [Function.comp_def, AlgHom.toLinearMap_apply, horbit] using
    hL.map' j.toLinearMap (LinearMap.ker_eq_bot.mpr j.injective)

end Hilbert12

#print axioms Hilbert12.linearIndependent_fibreMean
#print axioms Hilbert12.linearIndependent_fibreMean_orbit
