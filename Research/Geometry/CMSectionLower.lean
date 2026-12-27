import Research.Geometry.CMEffective
import Lib.General.Geometry.SerreTheorem

/-! Independent sections from a nonconstant pullback of a projective embedding. -/
noncomputable section
namespace TorsionFields.Geometry.CMModel
open AlgebraicGeometry CategoryTheory New New.Variety
open scoped MonoidalCategory

variable {k : Type} [Field k] {A B : Over (Spec (.of k))} {ι κ : Type}

/-- A nonzero section of the difference class multiplies all sections by the same
nonzero factor in fixed trivializations at a dominant field-valued point. -/
private lemma exists_multiplier {M : LineBundle A.left ι} {N : LineBundle A.left κ}
    {K : Type} [Field K] (p : Spec (.of K) ⟶ A.left) [IsSchemeTheoreticallyDominant p]
    [QuasiCompact p] {i : ι} {j : κ} (hi : LandsIn p (M.opens i)) (hj : LandsIn p (N.opens j))
    (h : Bounded (A := A) N.picClass M.picClass) :
    ∃ b : K, b ≠ 0 ∧ ∀ s : N.H0 k, ∃ r : M.H0 k, r.val i _ p = b * s.val j _ p := by
  obtain ⟨δ, D, hD, v, hv⟩ := h
  have heq : (M.mul N.inv).picClass = D.picClass := by rw [hD, sub_eq_add_neg]; rfl
  obtain ⟨u, hu⟩ := LineBundle.picClass_eq_iff.mp heq
  obtain ⟨w, hw, -, hwval⟩ :=
    LineBundle.exists_isSection_eq_mul (𝟙 A.left) hu.1 v.prop.1 (by simp)
  refine ⟨w (i, j) _ p, ?_, fun s ↦ ?_⟩
  · obtain ⟨d, hd⟩ := D.exists_landsIn p
    have hij : LandsIn p ((M.mul N.inv).opens (i, j)) := landsIn_inf.mpr ⟨hi, hj⟩
    have he : w (i, j) _ p = u ((i, j), d) _ p * v.val d _ p := hwval _ _ _ p hij hd
    rw [he]
    exact mul_ne_zero (hu.2 ((i, j), d) _ p (landsIn_inf.mpr ⟨hij, hd⟩)).ne_zero
      (fun he' ↦ hv (eq_zero_of_apply_eq_zero_of_dominant p hd v he'))
  · obtain ⟨r, hr, hr₀, hrval⟩ :=
      LineBundle.exists_isSection_eq_mul (𝟙 A.left) hw s.prop.1 (by simp)
    exact ⟨⟨r, hr, hr₀⟩, hrval i j _ p hi hj⟩

/-- If all coordinates were multiples of the `i`th, both images would be in the
`i`th chart and would have identical affine coordinates. -/
private lemma exists_nonproportional {L : LineBundle B.left κ} (emb : L.IsProjEmbedding B.hom)
    (h : A ⟶ B) {x y : 𝟙_ _ ⟶ A} (hxy : x ≫ h ≠ y ≫ h) (i : κ) :
    ∃ j : κ, ∀ c : k, coordSection (emb.isLinearSystem.pull h.left) j ≠
      c • coordSection (emb.isLinearSystem.pull h.left) i := by
  let P := L.pull h.left
  have lin : P.IsLinearSystem := emb.isLinearSystem.pull h.left
  by_contra! hprop
  choose c hc using hprop
  have value (a : 𝟙_ _ ⟶ A) (l j : κ) :
      P.transition l j (.of k) a.left = c j * P.transition l i (.of k) a.left := by
    have he := congrArg (fun s : P.H0 k ↦ s.val l (.of k) a.left) (hc j)
    have ha : a.left ≫ A.hom = 𝟙 (Spec (.of k)) := Over.w a
    change P.transition l j (.of k) a.left =
      (Spec.preimage (a.left ≫ A.hom)).hom (c j) * P.transition l i (.of k) a.left at he
    rw [ha, Spec.preimage_id] at he
    exact he
  have land (a : 𝟙_ _ ⟶ A) : LandsIn a.left (P.opens i) := by
    obtain ⟨l, hl⟩ := P.exists_landsIn (B := .of k) a.left
    apply ((lin.isHomogeneousCoords_transition hl).landsIn_iff_isUnit i).mpr
    exact IsUnit.of_mul_eq_one_right _ ((value a l l).symm.trans (P.transition_self l _ _ hl))
  apply hxy
  apply Over.OverMorphism.ext
  refine emb.eq_of_transition_eq (A := .of k) (i := i) (land x) (land y) (fun j ↦ ?_)
    ((Over.w (x ≫ h)).trans (Over.w (y ≫ h)).symm)
  change P.transition i j (.of k) x.left = P.transition i j (.of k) y.left
  rw [value x i j, value y i j, P.transition_self i _ _ (land x), P.transition_self i _ _ (land y)]

/-- A monomial with `n` copies of coordinate `j` and `t - n` copies of coordinate
`i` reads as the `n`th power of the affine coordinate on the diagonal chart. -/
private lemma exists_power_reading {P : LineBundle A.left κ} (lin : P.IsLinearSystem)
    {R : CommRingCat} (p : Spec R ⟶ A.left) {i : κ} (hi : LandsIn p (P.opens i)) (j : κ)
    {t : ℕ} (n : Fin (t + 1)) :
    ∃ s : (P.pow t).H0 k, s.val (fun _ ↦ i) R p = P.transition i j R p ^ n.val := by
  obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq
    (show n.val ≤ (Finset.univ : Finset (Fin t)).card by simpa using Nat.le_of_lt_succ n.isLt)
  let d : Fin t → κ := fun a ↦ if a ∈ S then j else i
  have lin' : (P.pow t).IsLinearSystem := LineBundle.IsLinearSystem.pi fun _ : Fin t ↦ lin
  refine ⟨coordSection lin' d, ?_⟩
  change (P.pow t).transition (fun _ ↦ i) d R p = _
  rw [pow_transition_apply]
  have factor (a : Fin t) :
      P.transition i (d a) R p = if a ∈ S then P.transition i j R p else 1 := by
    unfold d
    split
    · rfl
    · exact P.transition_self i R p hi
  simp only [factor, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, hS]

private lemma independent_scaled_powers {K : Type} [Field K] [Algebra k K] {z b : K}
    (hz : Transcendental k z) (hb : b ≠ 0) (t : ℕ) :
    LinearIndependent k (fun n : Fin (t + 1) ↦ b * z ^ n.val) := by
  open Polynomial in
    have hpow : LinearIndependent k (fun n : ℕ ↦ z ^ n) := by
      simpa [Function.comp_def, monomial_one_right_eq_X_pow] using
        (basisMonomials k).linearIndependent.map' (aeval z).toLinearMap
          (LinearMap.ker_eq_bot.mpr (transcendental_iff_injective.mp hz))
  exact (hpow.comp (fun n : Fin (t + 1) ↦ n.val) Fin.val_injective).map' (LinearMap.mulLeft k b)
    (LinearMap.ker_eq_bot.mpr (mul_right_injective₀ hb))

/-- If two rational points have different images in the projective embedding,
a bound by `M` for the `t`th power of the pullback forces at least `t+1`
independent sections of `M`. -/
theorem succ_le_finrank_of_bounded [IsAlgClosed k] [IsAbelianScheme A] [IsAbelianScheme B]
    {M : LineBundle A.left ι} [Module.Finite k (M.H0 k)] {L : LineBundle B.left κ} [Finite κ]
    (emb : L.IsProjEmbedding B.hom) (h : A ⟶ B) {x y : 𝟙_ _ ⟶ A} (hxy : x ≫ h ≠ y ≫ h)
    {t : ℕ} (bound : Bounded (A := A) (t • (L.pull h.left).picClass) M.picClass) :
    t + 1 ≤ Module.finrank k (M.H0 k) := by
  let P := L.pull h.left
  have lin : P.IsLinearSystem := emb.isLinearSystem.pull h.left
  let η := genericPoint A.left
  let F := A.left.residueField η
  let p : Spec F ⟶ A.left := A.left.fromSpecResidueField η
  have : IsDominant p :=
    ⟨by simp [DenseRange, p, F, η, dense_iff_closure_eq, Scheme.range_fromSpecResidueField]⟩
  have : IsSchemeTheoreticallyDominant p := .of_isDominant p
  let : Algebra k F := (Spec.preimage (p ≫ A.hom)).hom.toAlgebra
  obtain ⟨i, hi⟩ := P.exists_landsIn p
  obtain ⟨j, hj⟩ := exists_nonproportional emb h hxy i
  let z : F := P.transition i j F p
  have hz : Transcendental k z := by
    intro halg
    have hm := mem_algebraicClosure_iff.mpr halg
    rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure k F)] at hm
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hm
    apply hj c
    apply sub_eq_zero.mp
    apply eq_zero_of_apply_eq_zero_of_dominant p hi
    change z - algebraMap k F c * P.transition i i F p = 0
    rw [hc, P.transition_self i F p hi, mul_one, sub_self]
  obtain ⟨a, ha⟩ := M.exists_landsIn p
  have hp : LandsIn p ((P.pow t).opens (fun _ ↦ i)) := (landsIn_iInf p).mpr fun _ ↦ hi
  obtain ⟨b, hb, mul⟩ := exists_multiplier (K := F) p ha hp
    (by rw [LineBundle.picClass_pow]; exact bound)
  have readings (n : Fin (t + 1)) : ∃ r : M.H0 k, r.val a F p = b * z ^ n.val := by
    obtain ⟨s, hs⟩ := exists_power_reading lin p hi j n
    obtain ⟨r, hr⟩ := mul s
    exact ⟨r, hr.trans (congrArg (b * ·) hs)⟩
  choose r hr using readings
  let ev : M.H0 k →ₗ[k] F :=
    { toFun s := s.val a F p, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  have hlin : LinearIndependent k r := by
    apply LinearIndependent.of_comp ev
    rw [show ev ∘ r = fun n ↦ b * z ^ n.val from funext hr]
    exact independent_scaled_powers hz hb t
  simpa only [Fintype.card_fin] using hlin.fintype_card_le_finrank

end TorsionFields.Geometry.CMModel
