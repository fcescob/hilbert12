import Lib.Adelic.Adeles.Basic
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Trace.Basic

noncomputable section

open NumberField New
open scoped nonZeroDivisors

namespace TorsionFields.Geometry.CMModel

/- The two integral splitting lemmas adapt AxiomMath/erh-totally-real,
`New/Derivatives/Vacuum/BottomCMModelConstruction.lean`, to the base E and extension F.
We realize the resulting projection on complex coordinates by the relative trace pairing. -/
private theorem baseIntegers_saturated {E F : Type} [Field E] [Field F] [Algebra E F]
    {a : 𝓞 E} (ha : a ≠ 0) {x : 𝓞 F}
    (hx : a • x ∈ LinearMap.range (Algebra.linearMap (𝓞 E) (𝓞 F))) :
    x ∈ LinearMap.range (Algebra.linearMap (𝓞 E) (𝓞 F)) := by
  obtain ⟨y, hy⟩ := hx
  have haE : (a : E) ≠ 0 := by exact_mod_cast ha
  have eq : algebraMap E F ((y : E) / a) = (x : F) := by
    rw [map_div₀, div_eq_iff ((map_ne_zero (algebraMap E F)).mpr haE)]
    exact (congrArg (fun t : 𝓞 F ↦ (t : F)) hy).trans (mul_comm _ _)
  have hi : IsIntegral ℤ ((y : E) / a) :=
    isIntegral_algebraMap_iff.mp (by rw [eq]; exact x.isIntegral_coe)
  exact ⟨⟨_, hi⟩, Subtype.ext eq⟩

private theorem exists_baseIntegers_retraction (E F : Type) [Field E] [NumberField E]
    [Field F] [NumberField F] [Algebra E F] :
    ∃ f : 𝓞 F →ₗ[𝓞 E] 𝓞 E, ∀ a : 𝓞 E, f (algebraMap (𝓞 E) (𝓞 F) a) = a := by
  let i := Algebra.linearMap (𝓞 E) (𝓞 F)
  let L := LinearMap.range i
  have : Module.IsTorsionFree (𝓞 E) ((𝓞 F) ⧸ L) := by
    apply Module.IsTorsionFree.of_smul_eq_zero
    intro a q h
    by_cases ha : a = 0
    · exact Or.inl ha
    obtain ⟨x, rfl⟩ := L.mkQ_surjective q
    exact Or.inr ((Submodule.Quotient.mk_eq_zero L).mpr
      (baseIntegers_saturated ha ((Submodule.Quotient.mk_eq_zero L).mp h)))
  have : Module.FinitePresentation (𝓞 E) ((𝓞 F) ⧸ L) := Module.finitePresentation_of_finite _ _
  have : Module.Projective (𝓞 E) ((𝓞 F) ⧸ L) := Module.Flat.projective_of_finitePresentation
  obtain ⟨s, hs⟩ := L.mkQ.exists_rightInverse_of_surjective L.range_mkQ
  let e := LinearMap.id - s.comp L.mkQ
  have he (x : 𝓞 F) : e x ∈ L := by
    apply (Submodule.Quotient.mk_eq_zero L).mp
    change L.mkQ (x - s (L.mkQ x)) = 0
    rw [map_sub, ← LinearMap.comp_apply, hs, LinearMap.id_apply, sub_self]
  let j := LinearEquiv.ofInjective i (RingOfIntegers.algebraMap.injective E F)
  refine ⟨j.symm.toLinearMap.comp (e.codRestrict L he), fun a ↦ j.injective ?_⟩
  change j (j.symm ⟨e (i a), he _⟩) = j a
  rw [j.apply_symm_apply]
  apply Subtype.ext
  change i a - s (L.mkQ (i a)) = i a
  rw [show L.mkQ (i a) = 0 from (Submodule.Quotient.mk_eq_zero L).mpr ⟨a, rfl⟩, map_zero, sub_zero]

/-- A trace-one coefficient in the relative codifferent, obtained by localizing the
integral retraction. The coefficient itself need not be integral. -/
private theorem exists_trace_retraction (E F : Type) [Field E] [NumberField E]
    [Field F] [NumberField F] [Algebra E F] :
    ∃ c : F, Algebra.trace E F c = 1 ∧
      ∀ x : 𝓞 F, ∃ y : 𝓞 E, Algebra.trace E F (c * (x : F)) = (y : E) := by
  obtain ⟨f, hf⟩ := exists_baseIntegers_retraction E F
  let j := (IsScalarTower.toAlgHom (𝓞 E) (𝓞 F) F).toLinearMap
  let k := Algebra.linearMap (𝓞 E) E
  let g := IsLocalizedModule.mapExtendScalars (𝓞 E)⁰ j k E f
  let e := (Algebra.traceForm E F).toDual (traceForm_nondegenerate E F)
  obtain ⟨c, hc⟩ := e.surjective g
  have ht (x : 𝓞 F) : Algebra.trace E F (c * (x : F)) = (f x : E) := by
    change e c (j x) = k (f x)
    rw [hc]
    exact IsLocalizedModule.map_apply (𝓞 E)⁰ j k f x
  refine ⟨c, ?_, fun x ↦ ⟨f x, ht x⟩⟩
  have hf1 : f 1 = 1 := by simpa using hf 1
  simpa [hf1] using ht 1

variable {E F : Type} [Field E] [CMType E] [Field F] [CMType F] [Algebra E F]

/-- Over a chosen embedding of the base, *all* extensions are chosen embeddings.
The alternative would make the chosen embedding of the base real. -/
private theorem selected_extension
    (h : ∀ w : InfinitePlace F, ∃ v : InfinitePlace E, (Φ w).comp (algebraMap E F) = Φ v)
    {σ : F →+* ℂ} {v : InfinitePlace E} (hs : σ.comp (algebraMap E F) = Φ v) :
    Φ (InfinitePlace.mk σ) = σ := by
  rcases InfinitePlace.mk_eq_iff.mp (mk_Φ (InfinitePlace.mk σ)).symm with hσ | hσ
  · exact hσ.symm
  obtain ⟨u, hu⟩ := h (InfinitePlace.mk σ)
  have he : ComplexEmbedding.conjugate (Φ v) = Φ u := by
    rw [← hs, ← hu, ← hσ]
    rfl
  have hv : v = u := (mk_Φ v).symm.trans
    ((InfinitePlace.mk_eq_iff.mpr (Or.inr he)).trans (mk_Φ u))
  subst u
  exact (IsTotallyComplex.complexEmbedding_not_isReal (Φ v) he).elim

private def periodInclusion (E F : Type) [Field E] [CMType E] [Field F] [CMType F]
    [Algebra E F] : (InfinitePlace E × Unit → ℂ) →L[ℂ] (InfinitePlace F × Unit → ℂ) :=
  ContinuousLinearMap.pi fun w ↦
    ContinuousLinearMap.proj (InfinitePlace.mk ((Φ w.1).comp (algebraMap E F)), ())

/-- The trace in the coordinate `v` sums the chosen coordinates above `v`, weighted by
`σ c`. It is linear over the whole algebra of base coordinates. -/
private theorem exists_trace_coordinate
    (h : ∀ w : InfinitePlace F, ∃ v : InfinitePlace E, (Φ w).comp (algebraMap E F) = Φ v)
    (c : F) (v : InfinitePlace E) :
    ∃ T : (InfinitePlace F × Unit → ℂ) →L[ℂ] ℂ,
      (∀ x : F, T (fun w ↦ Φ w.1 x) = Φ v (Algebra.trace E F (c * x))) ∧
      ∀ d z, T (periodInclusion E F d * z) = d (v, ()) * T z := by
  let : Algebra E ℂ := (Φ v).toAlgebra
  have hs (σ : F →ₐ[E] ℂ) : σ.toRingHom.comp (algebraMap E F) = Φ v :=
    RingHom.ext fun x ↦ σ.commutes x
  let T : (InfinitePlace F × Unit → ℂ) →L[ℂ] ℂ := ∑ σ : F →ₐ[E] ℂ,
    σ c • ContinuousLinearMap.proj (InfinitePlace.mk σ.toRingHom, ())
  refine ⟨T, ?_, ?_⟩
  · intro x
    change T _ = algebraMap E ℂ (Algebra.trace E F (c * x))
    unfold T
    rw [trace_eq_sum_embeddings, sum_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      selected_extension h (hs σ), map_mul]
    rfl
  · intro d z
    simp only [T, sum_apply, smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [periodInclusion, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply,
      selected_extension h (hs σ), hs, mk_Φ]
    exact mul_left_comm _ _ _

/-- For an induced CM type, the inclusion of period spaces splits complex-linearly and
`𝓞 E`-equivariantly. Both maps preserve the respective maximal-order period lattices. -/
theorem exists_period_retraction (E F : Type) [Field E] [CMType E] [Field F] [CMType F]
    [Algebra E F]
    (h : ∀ w : InfinitePlace F, ∃ v : InfinitePlace E, (Φ w).comp (algebraMap E F) = Φ v) :
    ∃ (i : (InfinitePlace E × Unit → ℂ) →L[ℂ] (InfinitePlace F × Unit → ℂ))
      (r : (InfinitePlace F × Unit → ℂ) →L[ℂ] (InfinitePlace E × Unit → ℂ)),
      (∀ z, r (i z) = z) ∧
      (∀ a : E, i (fun v ↦ Φ v.1 a) = fun w ↦ Φ w.1 (algebraMap E F a)) ∧
      (∀ a : 𝓞 F, ∃ b : 𝓞 E, r (fun w ↦ Φ w.1 (a : F)) = fun v ↦ Φ v.1 (b : E)) ∧
      (∀ (a : 𝓞 E) z, i (fun v ↦ Φ v.1 (a : E) * z v) =
        fun w ↦ Φ w.1 (algebraMap E F (a : E)) * i z w) ∧
      ∀ (a : 𝓞 E) z, r (fun w ↦ Φ w.1 (algebraMap E F (a : E)) * z w) =
        fun v ↦ Φ v.1 (a : E) * r z v := by
  obtain ⟨c, hc, hint⟩ := exists_trace_retraction E F
  choose T hT hmul using exists_trace_coordinate h c
  let i := periodInclusion E F
  let r := ContinuousLinearMap.pi fun v : InfinitePlace E × Unit ↦ T v.1
  have hi (a : E) : i (fun v ↦ Φ v.1 a) = fun w ↦ Φ w.1 (algebraMap E F a) := by
    funext w
    obtain ⟨v, hv⟩ := h w.1
    change Φ (InfinitePlace.mk ((Φ w.1).comp (algebraMap E F))) a =
      ((Φ w.1).comp (algebraMap E F)) a
    rw [hv, mk_Φ]
  have hr (d z) : r (i d * z) = d * r z := by
    funext v
    exact hmul v.1 d z
  have hr1 : r 1 = 1 := by
    funext v
    have H := hT v.1 1
    simp only [map_one, mul_one, hc] at H
    exact H
  refine ⟨i, r, ?_, hi, ?_, ?_, ?_⟩
  · intro z
    simpa only [mul_one, hr1] using hr z 1
  · intro a
    obtain ⟨b, hb⟩ := hint a
    refine ⟨b, ?_⟩
    funext v
    exact (hT v.1 a).trans (congrArg (Φ v.1) hb)
  · intro a z
    change i (fun v ↦ Φ v.1 (a : E)) * i z = _
    rw [hi]
    rfl
  · intro a z
    have H := hr (fun v ↦ Φ v.1 (a : E)) z
    rw [hi] at H
    exact H

#print axioms exists_period_retraction

end TorsionFields.Geometry.CMModel
