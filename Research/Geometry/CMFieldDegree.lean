import Research.Geometry.HalfRows
import Research.ExponentialCM
import Research.SplitRadicands
import Mathlib.Algebra.QuadraticAlgebra.Basic

noncomputable section
namespace TorsionFields.Geometry

open NumberField TorsionFields.Rigidity.CM
open scoped Classical Pointwise

variable {F : Type} [Field F] [NumberField F] [IsGalois ℚ F] {a : F}

/-- Flip the roots above one embedding of `F` and fix those above all other embeddings.
The automorphism of the algebraic closure is extended to the full complex field. -/
private theorem exists_root_flip
    (ha : IndependentRadicands (fun σ : Gal(F/ℚ) => σ (-a))) (i₀ : Emb F) :
    ∃ g : Aut, ∀ i : Emb F, g • i = i ∧
      ∀ z : ℂ, z ^ 2 = i (-a) → g z = if i = i₀ then -z else z := by
  let : Algebra F ℂ := i₀.toRingHom.toAlgebra
  let j : AlgebraicClosure F →ₐ[F] ℂ := IsAlgClosed.lift
  choose b hb using fun σ : Gal(F/ℚ) => IsAlgClosed.exists_pow_nat_eq
    (algebraMap F (AlgebraicClosure F) (σ (-a))) (show 0 < 2 by decide)
  obtain ⟨s, hs⟩ := ha.exists_sign_change hb {1}
  obtain ⟨g, hg⟩ := exists_complex_aut_between j (j.comp s.toAlgHom)
  refine ⟨g.restrictScalars ℚ, fun i => ?_⟩
  obtain ⟨u, hu⟩ := exists_complex_aut_between i₀ i
  let τ := u.restrictNormal F
  have hi (r : F) : i₀ (τ r) = i r := (u.restrictNormal_commutes F r).trans (hu r)
  have he : τ = 1 ↔ i = i₀ := by
    constructor
    · intro h
      exact AlgHom.ext fun r => (hi r).symm.trans (congrArg i₀ (DFunLike.congr_fun h r))
    · intro h
      exact AlgEquiv.ext fun r => i₀.injective ((hi r).trans (DFunLike.congr_fun h r))
  constructor
  · refine AlgHom.ext fun r => ?_
    change g (i r) = i r
    rw [← hi r]
    exact g.commutes _
  intro z hz
  have hroot : j (b τ) ^ 2 = i (-a) := by
    rw [← map_pow, hb, j.commutes]
    exact hi _
  have hflip : g (j (b τ)) = if i = i₀ then -j (b τ) else j (b τ) := by
    rw [hg, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hs, Set.mem_singleton_iff, he,
      apply_ite j, map_neg]
  change g z = _
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hz.trans hroot.symm) with rfl | rfl
  · exact hflip
  · rw [map_neg, hflip]; split <;> rfl

variable [IsTotallyReal F]

/-- Embeddings in the same fiber over the real field are precisely a conjugate pair.
Independence lets the action exchange that pair alone. -/
theorem isCMField_and_independentFlips_of_independentRadicands
    (hpos : ∀ φ : F →+* ℝ, 0 < φ a)
    (ha : IndependentRadicands (fun σ : Gal(F/ℚ) => σ (-a)))
    {K : Type} [Field K] [NumberField K] [Algebra F K] {t : K}
    (ht : t ^ 2 = algebraMap F K (-a)) (hgen : Algebra.adjoin F {t} = ⊤) :
    IsCMField K ∧ IndependentFlips Aut (fun i : Emb K => cc • i) := by
  let ρ (i : Emb K) : Emb F := i.comp (algebraMap F K).toRatAlgHom
  have hext {i j : Emb K} (h : ρ i = ρ j) (he : i t = j t) : i = j := by
    apply AlgHom.ext
    intro x
    have hx : x ∈ Algebra.adjoin F {t} := hgen.symm ▸ Algebra.mem_top
    induction hx using Algebra.adjoin_induction with
    | mem y hy => rwa [Set.mem_singleton_iff.mp hy]
    | algebraMap r => exact DFunLike.congr_fun h r
    | add _ _ _ _ hx hy => rw [map_add, map_add, hx, hy]
    | mul _ _ _ _ hx hy => rw [map_mul, map_mul, hx, hy]
  have hcc (i : Emb K) : ρ (cc • i) = ρ i :=
    AlgHom.ext fun r => DFunLike.congr_fun (ComplexEmbedding.isReal_iff.mp
      (IsTotallyReal.complexEmbedding_isReal (ρ i).toRingHom)) r
  have hne (i : Emb K) : cc • i ≠ i := by
    intro hi
    have hr : ComplexEmbedding.IsReal i.toRingHom := ComplexEmbedding.isReal_iff.mpr
      (RingHom.ext fun x => DFunLike.congr_fun hi x)
    let ψ := hr.embedding
    have hn := neg_lt_zero.mpr (hpos (ψ.comp (algebraMap F K)))
    change -ψ (algebraMap F K a) < 0 at hn
    rw [← map_neg, ← map_neg, ← ht, map_pow] at hn
    exact (sq_nonneg _).not_gt hn
  have hpair {i j : Emb K} (h : ρ i = ρ j) : i t = j t ∨ i t = -j t := by
    rw [← sq_eq_sq_iff_eq_or_eq_neg, ← map_pow, ← map_pow, ht]
    exact DFunLike.congr_fun h (-a)
  have hneg (i : Emb K) : (cc • i) t = -i t :=
    (hpair (hcc i)).resolve_left fun he => hne i (hext (hcc i) he)
  have hcm : IsCMField K := by
    refine isCMField_of_cc_commute (fun g i => hext ?_ ?_) hne
    · exact (hcc _).trans (congrArg (g • ·) (hcc i).symm)
    · rw [hneg, emb_smul_apply, emb_smul_apply, hneg, map_neg]
  refine ⟨hcm, fun i => ?_⟩
  obtain ⟨g, hg⟩ := exists_root_flip ha (ρ i)
  have hflip (j : Emb K) : (g • j) t = if ρ j = ρ i then -j t else j t :=
    (hg (ρ j)).2 (j t) (by rw [← map_pow, ht]; rfl)
  have he : g • i = cc • i := hext ((hg (ρ i)).1.trans (hcc i).symm)
    (by rw [hflip, ite_eq_left rfl, hneg])
  refine ⟨g, he, ?_, ?_⟩
  · rw [← cc_commute_of_isCMField, he, ← mul_smul, cc_mul, one_smul]
  intro j hj hjc
  have hn : ρ j ≠ ρ i := by
    intro h
    rcases hpair h with h' | h'
    · exact hj (hext h h')
    · exact hjc (hext (h.trans (hcc i).symm) (h'.trans (hneg i).symm))
  exact hext (hg (ρ j)).1 (by rw [hflip, ite_eq_right hn])

/-- Adjoining a square root of `-a` gives a CM field of degree `2g` in which every
half row has the full orbit of `2^g` choices. -/
theorem exists_cmField_of_independentRadicands {g : ℕ} (hdeg : Module.finrank ℚ F = g)
    (hpos : ∀ φ : F →+* ℝ, 0 < φ a)
    (ha : IndependentRadicands (fun σ : Gal(F/ℚ) => σ (-a))) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsCMField K),
      (∃ (_ : Algebra F K) (t : K), t ^ 2 = algebraMap F K (-a) ∧ Algebra.adjoin F {t} = ⊤) ∧
      Module.finrank ℚ K = 2 * g ∧ ∀ B : Row K, HalfRow B → (MulAction.orbit Aut B).ncard = 2 ^ g := by
  have hns : ¬ IsSquare (-a) := by simpa using ha {1} (Finset.singleton_nonempty _)
  let : Fact (∀ r : F, r ^ 2 ≠ -a + 0 * r) := ⟨fun r h =>
    hns ⟨r, by simpa [sq] using h.symm⟩⟩
  let K := QuadraticAlgebra F (-a) 0
  let : NumberField K := NumberField.of_module_finite F K
  let t : K := QuadraticAlgebra.omega
  have ht : t ^ 2 = algebraMap F K (-a) := by
    rw [sq, QuadraticAlgebra.omega_mul_omega_eq_algebraMap, map_zero, zero_mul, add_zero]
  have hgen : Algebra.adjoin F {t} = ⊤ := QuadraticAlgebra.adjoin_omega_eq_top
  obtain ⟨hcm, hflip⟩ := isCMField_and_independentFlips_of_independentRadicands hpos ha ht hgen
  have hd : Module.finrank ℚ K = 2 * g := by
    rw [← Module.finrank_mul_finrank ℚ F K, hdeg, QuadraticAlgebra.finrank_eq_two, mul_comm]
  refine ⟨K, inferInstance, inferInstance, hcm, ⟨inferInstance, t, ht, hgen⟩, hd, fun B hB => ?_⟩
  exact hflip.orbit_ncard (fun i => by simp only [← mul_smul, cc_mul, one_smul])
    cc_commute_of_isCMField ((AlgHom.card ℚ K ℂ).trans hd)
    (by simpa only [map_one, MulAut.one_apply] using hB 1)

#print axioms exists_cmField_of_independentRadicands

end TorsionFields.Geometry
