import Research.Geometry.WeiConjugateNorm

/-! Descent of conjugation-invariant finite idèles to the maximal real subfield. -/
noncomputable section
namespace TorsionFields.Geometry.Wei
open NumberField
open scoped Classical TensorProduct
set_option maxHeartbeats 1300000

private lemma adeleCongr_id {F : Type} [Field F] [NumberField F] (x : AdeleRing (𝓞 F) F) :
    adeleCongr (AlgEquiv.refl : F ≃ₐ[ℚ] F) x = x :=
  (adeleCongr (AlgEquiv.refl : F ≃ₐ[ℚ] F)).injective (adeleCongr_trans .refl .refl x)

variable {K : Type} [Field K] [NumberField K] [IsCMField K]
local notation "c" => IsCMField.complexConj K
local notation "σ" => AlgEquiv.restrictScalars ℚ (IsCMField.complexConj K)

private lemma conj_trans_conj : AlgEquiv.trans σ σ = AlgEquiv.refl :=
  AlgEquiv.ext (IsCMField.complexConj_apply_apply K)

private lemma adele_conj_conj (x : AdeleRing (𝓞 K) K) :
    adeleCongr σ (adeleCongr σ x) = x := by
  rw [adeleCongr_trans, conj_trans_conj, adeleCongr_id]

lemma bar_bar (t : IdeleGroup K) : bar K (bar K t) = t := by
  rw [bar, ideleCongr_trans, conj_trans_conj]
  exact (ideleCongr (AlgEquiv.refl : K ≃ₐ[ℚ] K)).injective (ideleCongr_trans .refl .refl t)

lemma bar_finite_congr {t u : IdeleGroup K} (h : t.2 = u.2) : (bar K t).2 = (bar K u).2 := by
  apply RestrictedProduct.ext
  intro v
  change IdeleGroup.finiteComponent v (ideleCongr σ t) = IdeleGroup.finiteComponent v (ideleCongr σ u)
  rw [ideleCongr_finiteComponent, ideleCongr_finiteComponent,
    IdeleGroup.finiteComponent_apply, IdeleGroup.finiteComponent_apply, h]

/-- The archimedean idempotent tests the infinite component. Its conjugate
is supported at infinity, so multiplication by an idèle with infinite part one
fixes that conjugate. -/
private lemma bar_infinite_one {t : IdeleGroup K} (ht : t.1 = 1) : (bar K t).1 = 1 := by
  let e : AdeleRing (𝓞 K) K := (1, 0)
  let x := (IdeleGroup.equivAdeleRingUnits t).val
  have h0 : (adeleCongr σ e).2 = 0 := by
    apply RestrictedProduct.ext
    intro v
    exact (adeleCongr_finiteComponent σ e v).trans (map_zero (finitePlaceAdicCompletionCongrHom σ v))
  have h1 : x.1 = 1 := congrArg Units.val ht
  have hx : x * adeleCongr σ e = adeleCongr σ e := by
    apply Prod.ext
    · change x.1 * (adeleCongr σ e).1 = (adeleCongr σ e).1
      rw [h1, one_mul]
    · change x.2 * (adeleCongr σ e).2 = (adeleCongr σ e).2
      rw [h0, mul_zero]
  have he := congrArg (adeleCongr σ) hx
  rw [map_mul, adele_conj_conj] at he
  apply Units.ext
  change (adeleCongr σ x).1 = 1
  have hfst := congrArg Prod.fst he
  change (adeleCongr σ x).1 * 1 = 1 at hfst
  rwa [mul_one] at hfst

/-- Conjugation of the top field in the tensor description is ordinary idèle
conjugation. On the first tensor factor the base change is the identity. -/
private lemma baseChange_conjugation (x : RelativeIdeleGroup (Plus K) K) :
    relativeIdeleBaseChangeMulEquiv (RelativeIdeleGroup.conjugationIdele (Plus K) K c x) =
      bar K (relativeIdeleBaseChangeMulEquiv x) := by
  let i : Plus K ≃ₐ[ℚ] Plus K := AlgEquiv.refl
  have h (a : Plus K) : σ (algebraMap (Plus K) K a) = algebraMap (Plus K) K (i a) :=
    AlgEquiv.commutes c a
  rw [bar, ← relativeIdeleBaseChangeMulEquiv_congrOfAlgEquiv i σ h]
  apply congrArg relativeIdeleBaseChangeMulEquiv
  apply Units.ext
  change RelativeIdeleGroup.conjugation (Plus K) K c x.val = relativeAdeleCongrOfAlgEquiv i σ h x.val
  generalize x.val = z
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | tmul a b =>
    rw [RelativeIdeleGroup.conjugation_tmul, relativeAdeleCongrOfAlgEquiv_tmul, adeleCongr_id]
    rfl

/-- A conjugation-fixed idèle descends, since conjugation generates the
whole relative Galois group. -/
theorem exists_extension_of_bar_fixed {t : IdeleGroup K} (ht : bar K t = t) :
    ∃ s : IdeleGroup (Plus K), IdeleGroup.extension (Plus K) K s = t := by
  let := RelativeIdeleGroup.relativeIdeleMulDistribMulAction (Plus K) K
  let j := relativeIdeleBaseChangeMulEquiv (K := Plus K) (L := K)
  let x := j.symm t
  have hx : relativeIdeleBaseChangeMulEquiv x = t := j.apply_symm_apply t
  have fixed : Subgroup.zpowers c ≤ MulAction.stabilizer Gal(K/Plus K) x := by
    rw [Subgroup.zpowers_le, MulAction.mem_stabilizer_iff, RelativeIdeleGroup.smul_def]
    apply j.injective
    exact (baseChange_conjugation x).trans (by rw [hx, ht])
  rw [IsCMField.zpowers_complexConj_eq_top] at fixed
  have mem : x ∈ (RelativeIdeleGroup.inclusion (Plus K) K).range := by
    rw [RelativeIdeleGroup.inclusion_range_eq_galoisFixedSubgroup]
    intro g
    exact MulAction.mem_stabilizer_iff.mp (fixed (Subgroup.mem_top g))
  obtain ⟨s, hs⟩ := mem
  exact ⟨s, (congrArg j hs).trans hx⟩

/-- No archimedean condition is needed for descent on the finite part. -/
theorem exists_extension_of_finite_bar_fixed {t : IdeleGroup K} (h : (bar K t).2 = t.2) :
    ∃ s : IdeleGroup (Plus K), (IdeleGroup.extension (Plus K) K s).2 = t.2 := by
  let u : IdeleGroup K := (1, t.2)
  have hu : bar K u = u := Prod.ext (bar_infinite_one (t := u) rfl)
    ((bar_finite_congr (t := u) (u := t) rfl).trans h)
  obtain ⟨s, hs⟩ := exists_extension_of_bar_fixed hu
  have he := congrArg Prod.snd hs
  exact ⟨s, he⟩

omit [IsCMField K] in
private lemma principal_finite_injective :
    Function.Injective (fun a : Kˣ ↦ (IdeleGroup.principalIdele K a).2) := by
  intro a b hab
  let v := RayClass.rationalPrime ⟨2, Nat.prime_two⟩
  have he := component_eq_of_finite_eq v (u := IdeleGroup.principalIdele K a)
    (t := IdeleGroup.principalIdele K b) hab
  rw [← relativeIdeleBaseChangeMulEquiv_principalIdele (K := ℚ),
    ← relativeIdeleBaseChangeMulEquiv_principalIdele (K := ℚ), component] at he
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply,
    RelativeIdeleGroup.finiteComponent_principalIdele] at he
  exact Units.ext (Algebra.TensorProduct.includeRight_injective
    (R := ℚ) (A := v.adicCompletion ℚ) (B := K) (algebraMap ℚ (v.adicCompletion ℚ)).injective
    (congrArg Units.val he))

local notation "C" => Units.mapEquiv (AlgEquiv.toMulEquiv (IsCMField.complexConj K))

private lemma bar_principal (a : Kˣ) : bar K (IdeleGroup.principalIdele K a) =
    IdeleGroup.principalIdele K (C a) := ideleCongr_principalIdele σ a

/-- Quadratic Hilbert 90. A nonzero value of `z + b * conj z` works, including
when `b = -1`, since the involution is not the identity. -/
private lemma hilbert90 {b : Kˣ} (hb : b * C b = 1) : ∃ a : Kˣ, a / C a = b := by
  have ex : ∃ z : K, z + b.val * c z ≠ 0 := by
    by_contra! hz
    have hb' : b.val = -1 := by
      have h := hz 1
      rw [map_one, mul_one, add_comm] at h
      exact eq_neg_of_add_eq_zero_left h
    apply IsCMField.complexConj_ne_one K
    refine AlgEquiv.ext fun z ↦ ?_
    have h := hz z
    rw [hb', neg_one_mul, ← sub_eq_add_neg, sub_eq_zero] at h
    exact h.symm
  obtain ⟨z, hz⟩ := ex
  have he : b.val * c b.val = 1 := congrArg Units.val hb
  refine ⟨Units.mk0 _ hz, div_eq_iff_eq_mul.mpr (Units.ext ?_)⟩
  change z + b.val * c z = b.val * c (z + b.val * c z)
  rw [map_add, map_mul, IsCMField.complexConj_apply_apply, mul_add, ← mul_assoc, he, one_mul, add_comm]

/-- A principal conjugate quotient is the only obstruction to descent modulo
principal finite idèles. Its generator has norm one by finite injectivity. -/
theorem exists_principal_mul_extension_of_div_bar {t : IdeleGroup K} {b : Kˣ}
    (hb : (t / bar K t).2 = (IdeleGroup.principalIdele K b).2) :
    ∃ (a : Kˣ) (s : IdeleGroup (Plus K)),
      t.2 = (IdeleGroup.principalIdele K a * IdeleGroup.extension (Plus K) K s).2 := by
  have hc := bar_finite_congr hb
  rw [map_div, bar_bar, bar_principal] at hc
  have hn : b * C b = 1 := by
    apply principal_finite_injective
    change (IdeleGroup.principalIdele K (b * C b)).2 = (IdeleGroup.principalIdele K 1).2
    rw [map_mul, Prod.snd_mul, ← hb, ← hc, ← Prod.snd_mul, div_mul_div_cancel, div_self', map_one]
  obtain ⟨a, ha⟩ := hilbert90 hn
  let u := t / IdeleGroup.principalIdele K a
  have hu : (bar K u).2 = u.2 := by
    symm
    apply div_eq_one.mp
    rw [← Prod.snd_div]
    unfold u
    rw [map_div, bar_principal, div_div_div_comm, ← map_div, ha, Prod.snd_div, hb, div_self']
  obtain ⟨s, hs⟩ := exists_extension_of_finite_bar_fixed hu
  refine ⟨a, s, ?_⟩
  rw [Prod.snd_mul, hs, show u = t / IdeleGroup.principalIdele K a from rfl, Prod.snd_div, mul_div_cancel]

#print axioms bar_bar
#print axioms bar_finite_congr
#print axioms exists_extension_of_bar_fixed
#print axioms exists_extension_of_finite_bar_fixed
#print axioms exists_principal_mul_extension_of_div_bar
end TorsionFields.Geometry.Wei
