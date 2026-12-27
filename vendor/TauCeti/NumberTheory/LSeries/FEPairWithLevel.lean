/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified excerpt for Lean 4.35.0-rc2 from TauCetiProject/TauCeti
   b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70, TauCeti.NumberTheory.LSeries.FEPairWithLevel. -/
module

public import Mathlib
public import TauCeti.Analysis.Asymptotics.Lemmas
public import TauCeti.MeasureTheory.Function.LocallyIntegrable
public import TauCeti.NumberTheory.LSeries.AbstractFuncEq

public section

noncomputable section

open Real Complex Filter Asymptotics Set MeasureTheory

open scoped Topology

namespace TauCeti

/-- A functional-equation pair with a level. The fields are those of Mathlib's `WeakFEPair`:
functions `f` and `g` locally integrable on `(0, ∞)`, equal to the constants `f₀` and `g₀` at `∞` up
to an error decaying faster than every power, a weight `k > 0` and a root number `ε ≠ 0`. The
transformation law is taken at a level `N > 0`: `f (1 / (N t)) = ε t ^ k g t`. At `N = 1` it is
Mathlib's law. Only the values of `f` and `g` on `(0, ∞)` enter the laws, so both are required to
vanish elsewhere. -/
structure FEPairWithLevel (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] where
  /-- The function whose completed Mellin transform is studied. -/
  f : ℝ → E
  /-- The dual function. -/
  g : ℝ → E
  /-- The weight, the exponent in the transformation law. -/
  k : ℝ
  /-- The root number. -/
  ε : ℂ
  /-- The constant term of `f` at `∞`. -/
  f₀ : E
  /-- The constant term of `g` at `∞`. -/
  g₀ : E
  /-- The level. -/
  N : ℝ
  hN : 0 < N
  hf_int : LocallyIntegrableOn f (Ioi 0)
  hg_int : LocallyIntegrableOn g (Ioi 0)
  hf_nonpos : ∀ t ≤ 0, f t = 0
  hg_nonpos : ∀ t ≤ 0, g t = 0
  hk : 0 < k
  hε : ε ≠ 0
  h_feq : ∀ t ∈ Ioi (0 : ℝ), f (1 / (N * t)) = (ε * ↑(t ^ k)) • g t
  hf_top (r : ℝ) : (f · - f₀) =O[atTop] (· ^ r)
  hg_top (r : ℝ) : (g · - g₀) =O[atTop] (· ^ r)

namespace FEPairWithLevel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A pair is determined by the values of its functions on `(0, ∞)`, its weight, root number,
constant terms and level. -/
theorem ext {P Q : FEPairWithLevel E} (hf : EqOn P.f Q.f (Ioi 0)) (hg : EqOn P.g Q.g (Ioi 0))
    (hk : P.k = Q.k) (hε : P.ε = Q.ε) (hf₀ : P.f₀ = Q.f₀) (hg₀ : P.g₀ = Q.g₀) (hN : P.N = Q.N) :
    P = Q := by
  have key {u v : ℝ → E} (huv : EqOn u v (Ioi 0)) (hu : ∀ t ≤ 0, u t = 0)
      (hv : ∀ t ≤ 0, v t = 0) : u = v := by
    funext t
    rcases le_or_gt t 0 with ht | ht
    · rw [hu t ht, hv t ht]
    · exact huv ht
  have hf' := key hf P.hf_nonpos Q.hf_nonpos
  have hg' := key hg P.hg_nonpos Q.hg_nonpos
  cases P
  cases Q
  dsimp only at hf' hg' hk hε hf₀ hg₀ hN
  subst hf' hg' hk hε hf₀ hg₀ hN
  rfl

end FEPairWithLevel

end TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

namespace TauCeti.FEPairWithLevel

variable (P : FEPairWithLevel E)

/-- The level transport to Mathlib's pair: `g` becomes `g (· / N)` and `ε` becomes `ε N ^ (-k)`.
The law at `t = x / N` reads `f (1 / x) = (ε N ^ (-k)) x ^ k g (x / N)`, which is Mathlib's law.
The transport moves neither `f`, `k`, `f₀` nor `g₀`. -/
def toWeakFEPair : WeakFEPair E where
  f := P.f
  g x := P.g (x / P.N)
  k := P.k
  ε := P.ε * ↑(P.N ^ (-P.k))
  f₀ := P.f₀
  g₀ := P.g₀
  hf_int := P.hf_int
  hg_int := by
    simpa only [smul_eq_mul, div_eq_inv_mul] using!
      P.hg_int.comp_smul_of_mapsTo (inv_ne_zero P.hN.ne') fun _ hx ↦ mul_pos (inv_pos.2 P.hN) hx
  hk := P.hk
  hε := mul_ne_zero P.hε (ofReal_ne_zero.mpr (rpow_pos_of_pos P.hN _).ne')
  h_feq x hx := by
    have hx' : (0 : ℝ) < x := hx
    have h := P.h_feq (x / P.N) (div_pos hx' P.hN)
    rw [mul_div_cancel₀ x P.hN.ne'] at h
    rw [h, Real.div_rpow hx'.le P.hN.le, Real.rpow_neg P.hN.le]
    congr 1
    push_cast
    ring
  hf_top := P.hf_top
  hg_top r := by
    simpa only [div_eq_inv_mul] using (P.hg_top r).comp_mul_left_rpow (inv_pos.2 P.hN)
      (tendsto_id.const_mul_atTop (inv_pos.2 P.hN)) (eventually_gt_atTop 0)

@[simp] theorem toWeakFEPair_f : P.toWeakFEPair.f = P.f := (rfl)

@[simp] theorem toWeakFEPair_g : P.toWeakFEPair.g = fun x ↦ P.g (x / P.N) := (rfl)

@[simp] theorem toWeakFEPair_k : P.toWeakFEPair.k = P.k := (rfl)

@[simp] theorem toWeakFEPair_ε : P.toWeakFEPair.ε = P.ε * ↑(P.N ^ (-P.k)) := (rfl)

@[simp] theorem toWeakFEPair_f₀ : P.toWeakFEPair.f₀ = P.f₀ := (rfl)

@[simp] theorem toWeakFEPair_g₀ : P.toWeakFEPair.g₀ = P.g₀ := (rfl)

/-- The pair read backwards at the same level: `g (1 / (N t)) = (ε⁻¹ N ^ k) t ^ k f t`. -/
def symm : FEPairWithLevel E where
  f := P.g
  g := P.f
  k := P.k
  ε := P.ε⁻¹ * ↑(P.N ^ P.k)
  f₀ := P.g₀
  g₀ := P.f₀
  N := P.N
  hN := P.hN
  hf_int := P.hg_int
  hg_int := P.hf_int
  hf_nonpos := P.hg_nonpos
  hg_nonpos := P.hf_nonpos
  hk := P.hk
  hε := mul_ne_zero (inv_ne_zero P.hε) (ofReal_ne_zero.mpr (rpow_pos_of_pos P.hN _).ne')
  h_feq t ht := by
    have ht' : (0 : ℝ) < t := ht
    have hN := P.hN
    have h := P.h_feq (1 / (P.N * t)) (one_div_pos.2 (mul_pos hN ht'))
    have hinv : 1 / (P.N * (1 / (P.N * t))) = t := by field_simp
    rw [hinv] at h
    rw [h, smul_smul, Real.div_rpow zero_le_one (by positivity), Real.one_rpow,
      Real.mul_rpow hN.le ht'.le]
    have h1 : ((P.N ^ P.k : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (rpow_pos_of_pos hN _).ne'
    have h2 : ((t ^ P.k : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (rpow_pos_of_pos ht' _).ne'
    push_cast
    field_simp [P.hε]
    simp
  hf_top := P.hg_top
  hg_top := P.hf_top

@[simp] theorem symm_f : P.symm.f = P.g := (rfl)

@[simp] theorem symm_g : P.symm.g = P.f := (rfl)

@[simp] theorem symm_k : P.symm.k = P.k := (rfl)

@[simp] theorem symm_ε : P.symm.ε = P.ε⁻¹ * ↑(P.N ^ P.k) := (rfl)

@[simp] theorem symm_f₀ : P.symm.f₀ = P.g₀ := (rfl)

@[simp] theorem symm_g₀ : P.symm.g₀ = P.f₀ := (rfl)

@[simp] theorem symm_N : P.symm.N = P.N := (rfl)

/-- The completed function `Λ(f, s)`: Mathlib's `WeakFEPair.Λ` of the transported pair, which
agrees with the Mellin transform of `f - f₀` on `Re s > k` (`hasMellin`) and continues it
meromorphically to `ℂ` with poles at most at `0` and `k`. -/
def Λ : ℂ → E := P.toWeakFEPair.Λ

@[simp]
theorem toWeakFEPair_Λ : P.toWeakFEPair.Λ = P.Λ := (rfl)

/-- On `Re s > k`, `Λ s` is the Mellin transform of `f - f₀`. -/
theorem hasMellin [CompleteSpace E] {s : ℂ} (hs : P.k < s.re) :
    HasMellin (P.f · - P.f₀) s (P.Λ s) :=
  P.toWeakFEPair.hasMellin hs

/-- `Λ` is differentiable away from `0` and `k`; the point `0` is regular when `f₀ = 0`, and `k`
when `g₀ = 0`. -/
theorem differentiableAt_Λ {s : ℂ} (hs : s ≠ 0 ∨ P.f₀ = 0) (hs' : s ≠ P.k ∨ P.g₀ = 0) :
    DifferentiableAt ℂ P.Λ s :=
  P.toWeakFEPair.differentiableAt_Λ hs hs'

/-- The continued Mellin transform at a positive level is meromorphic on the plane. -/
theorem meromorphic_Λ [CompleteSpace E] : Meromorphic P.Λ := P.toWeakFEPair.meromorphic_Λ

/-- Regularity of the continued Mellin transform is determined exactly by the constant terms. -/
@[simp]
theorem analyticAt_Λ_iff [CompleteSpace E] (s : ℂ) : AnalyticAt ℂ P.Λ s ↔
    (s ≠ 0 ∨ P.f₀ = 0) ∧ (s ≠ P.k ∨ P.g₀ = 0) :=
  P.toWeakFEPair.analyticAt_Λ_iff s

/-- The residue of `Λ` at `s = 0` is `-f₀`. -/
theorem Λ_residue_zero : Tendsto (fun s ↦ s • P.Λ s) (𝓝[≠] 0) (𝓝 (-P.f₀)) :=
  P.toWeakFEPair.Λ_residue_zero

/-- The residue of `Λ` at `s = k` is `ε N ^ (-k) g₀`. -/
theorem Λ_residue_k :
    Tendsto (fun s : ℂ ↦ (s - P.k) • P.Λ s) (𝓝[≠] (P.k : ℂ))
      (𝓝 ((P.ε * (P.N : ℂ) ^ (-(P.k : ℂ))) • P.g₀)) := by
  have h := P.toWeakFEPair.Λ_residue_k
  rwa [toWeakFEPair_ε, ofReal_cpow P.hN.le, ofReal_neg] at h

/-- The dual side of the transported pair is the continued Mellin transform of `g (· / N)`, which
is `N ^ s` times that of `g`. Stated off `0` and `k`, where both sides are values of continued
functions rather than junk values at poles. -/
theorem toWeakFEPair_symm_Λ [CompleteSpace E] {s : ℂ} (h0 : s ≠ 0) (hk : s ≠ P.k) :
    P.toWeakFEPair.symm.Λ s = (P.N : ℂ) ^ s • P.symm.Λ s := by
  have hfin : ({0, (P.k : ℂ)} : Set ℂ).Finite := (Set.finite_singleton _).insert _
  set U : Set ℂ := ({0, (P.k : ℂ)} : Set ℂ)ᶜ with hU
  have memU {z : ℂ} : z ∈ U ↔ z ≠ 0 ∧ z ≠ (P.k : ℂ) := by simp [hU, not_or]
  have hUo : IsOpen U := hfin.isClosed.isOpen_compl
  have hUc : IsPreconnected U := (Set.Countable.isConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num) hfin.countable).isPreconnected
  have hN0 : (P.N : ℂ) ≠ 0 := ofReal_ne_zero.mpr P.hN.ne'
  -- Both sides are analytic on the connected set `ℂ ∖ {0, k}`.
  have hL : AnalyticOnNhd ℂ P.toWeakFEPair.symm.Λ U := by
    refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) hUo
    obtain ⟨hz0, hzk⟩ := memU.mp hz
    exact (P.toWeakFEPair.symm.differentiableAt_Λ (.inl hz0) (.inl hzk)).differentiableWithinAt
  have hR : AnalyticOnNhd ℂ (fun z ↦ (P.N : ℂ) ^ z • P.symm.Λ z) U := by
    refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) hUo
    obtain ⟨hz0, hzk⟩ := memU.mp hz
    exact ((differentiableAt_id.const_cpow (.inl hN0)).smul
      (P.symm.differentiableAt_Λ (.inl hz0) (.inl hzk))).differentiableWithinAt
  have hmem : (P.k : ℂ) + 1 ∈ U := by
    refine memU.mpr ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have := congrArg Complex.re h
      simp only [add_re, ofReal_re, one_re, zero_re] at this
      linarith [P.hk]
    · simpa using congrArg Complex.re h
  -- They agree on `Re s > k`, where both are Mellin transforms.
  have hev : P.toWeakFEPair.symm.Λ =ᶠ[𝓝 ((P.k : ℂ) + 1)]
      fun z ↦ (P.N : ℂ) ^ z • P.symm.Λ z := by
    have hre : ∀ᶠ z in 𝓝 ((P.k : ℂ) + 1), P.k < z.re :=
      (continuous_re.tendsto _).eventually (lt_mem_nhds (by simp))
    filter_upwards [hre] with z hz
    rw [← (P.toWeakFEPair.symm.hasMellin hz).2, ← (P.symm.hasMellin hz).2]
    simp only [WeakFEPair.symm_f, WeakFEPair.symm_f₀, toWeakFEPair_g, toWeakFEPair_g₀, symm_f,
      symm_f₀]
    have h := mellin_comp_mul_right (fun t ↦ P.g t - P.g₀) z (inv_pos.mpr P.hN)
    simp only [← div_eq_mul_inv] at h
    refine h.trans ?_
    rw [ofReal_inv, inv_cpow _ _ (by rw [arg_ofReal_of_nonneg P.hN.le]; exact pi_ne_zero.symm),
      cpow_neg, inv_inv]
  exact hL.eqOn_of_preconnected_of_eventuallyEq hR hUc hmem hev (memU.mpr ⟨h0, hk⟩)

/-- The Mellin principle at level `N`: `Λ(f, s) = ε N ^ (-s) Λ(g, k - s)` off the poles `0`
and `k`. -/
theorem Λ_eq [CompleteSpace E] {s : ℂ} (h0 : s ≠ 0) (hk : s ≠ P.k) :
    P.Λ s = (P.ε * (P.N : ℂ) ^ (-s)) • P.symm.Λ (P.k - s) := by
  have h := P.toWeakFEPair.functional_equation (P.k - s)
  rw [toWeakFEPair_k, sub_sub_cancel, toWeakFEPair_Λ,
    P.toWeakFEPair_symm_Λ (sub_ne_zero.mpr hk.symm) (fun h' ↦ h0 (sub_eq_self.mp h')),
    smul_smul] at h
  rw [h, toWeakFEPair_ε, ofReal_cpow P.hN.le, mul_assoc,
    ← cpow_add _ _ (ofReal_ne_zero.mpr P.hN.ne')]
  congr 3
  push_cast
  ring

/-- **Pole-cleared entire completion** at level `N`: agrees with `(s * (s - k)) • Λ s` away from
`0` and `k`, and takes the removable values `k • f₀` at `0` and `k • ((ε N ^ (-k)) • g₀)`
at `k`. -/
def entireΛ : ℂ → E := P.toWeakFEPair.entireΛ

@[simp]
theorem toWeakFEPair_entireΛ : P.toWeakFEPair.entireΛ = P.entireΛ := (rfl)

/-- The pole-cleared completion at level `N` is entire on `ℂ`. -/
theorem differentiable_entireΛ : Differentiable ℂ P.entireΛ :=
  P.toWeakFEPair.differentiable_entireΛ

@[simp]
theorem entireΛ_zero : P.entireΛ 0 = (P.k : ℂ) • P.f₀ :=
  P.toWeakFEPair.entireΛ_zero

@[simp]
theorem entireΛ_k :
    P.entireΛ P.k = (P.k : ℂ) • ((P.ε * (P.N : ℂ) ^ (-(P.k : ℂ))) • P.g₀) := by
  rw [← toWeakFEPair_entireΛ, ← toWeakFEPair_k, WeakFEPair.entireΛ_k, toWeakFEPair_k,
    toWeakFEPair_g₀, toWeakFEPair_ε, ofReal_cpow P.hN.le, ofReal_neg]

/-- Away from the poles of `Λ` (at `s` unless `s = 0` with `f₀ ≠ 0` or `s = k` with `g₀ ≠ 0`),
`entireΛ s` equals `(s * (s - k)) • Λ s`. -/
theorem entireΛ_eq_smul_Λ {s : ℂ} (h0 : s ≠ 0 ∨ P.f₀ = 0) (hk : s ≠ P.k ∨ P.g₀ = 0) :
    P.entireΛ s = (s * (s - P.k)) • P.Λ s :=
  P.toWeakFEPair.entireΛ_eq_smul_Λ h0 hk

end TauCeti.FEPairWithLevel
