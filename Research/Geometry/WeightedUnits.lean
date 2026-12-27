import Research.Geometry.Statement
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem

/-! Characters with torsion values on global units, tested at every conjugate. -/

noncomputable section
namespace TorsionFields.Geometry

open NumberField NumberField.InfinitePlace NumberField.Units.dirichletUnitTheorem
open TorsionFields.Rigidity.CM Finset IntermediateField
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

/-- The logarithms indexed by embeddings, without multiplicities. -/
def unitLog (u : (𝓞 K)ˣ) (τ : Emb K) : ℝ := Real.log ‖τ (u : K)‖

private lemma value_at_place {v : Emb K → ℝ} (hv : ∀ τ, v (cc • τ) = v τ) (φ : K →+* ℂ) :
    v (InfinitePlace.mk φ).embedding.toRatAlgHom = v φ.toRatAlgHom := by
  rcases embedding_mk_eq φ with h | h <;> rw [h]
  exact hv φ.toRatAlgHom

/-- Real places count once and nonreal places twice. -/
private lemma sum_by_place {v : Emb K → ℝ} (hv : ∀ τ, v (cc • τ) = v τ) :
    ∑ τ, v τ = ∑ w : InfinitePlace K, w.mult * v w.embedding.toRatAlgHom := by
  rw [← Fintype.sum_equiv (RingHom.equivRatAlgHom K ℂ) (fun φ => v φ.toRatAlgHom) v
    (fun _ => rfl), ← sum_fiberwise univ InfinitePlace.mk (fun φ => v φ.toRatAlgHom)]
  refine sum_congr rfl fun w _ => ?_
  rw [← card_filter_mk_eq, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun φ hφ => ?_
  rw [← (mem_filter.mp hφ).2, value_at_place hv]

private lemma span_unitLog_subset {v : Emb K → ℝ}
    (hv : v ∈ Submodule.span ℝ (Set.range (unitLog (K := K)))) :
    v ∈ logPlane ℝ (cc • ·) := by
  induction hv using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨u, rfl⟩ := h
    have hc (τ : Emb K) : unitLog u (cc • τ) = unitLog u τ :=
      congrArg Real.log (Complex.norm_conj (τ (u : K)))
    refine ⟨hc, ?_⟩
    rw [sum_by_place hc]
    simpa only [unitLog, RingHom.toRatAlgHom_apply, norm_embedding_eq] using
      NumberField.Units.sum_mult_mul_log u
  | zero => simp [logPlane]
  | add v w _ _ hv hw =>
    exact ⟨fun τ => by rw [Pi.add_apply, hv.1, hw.1, Pi.add_apply], by
      simp only [Pi.add_apply, sum_add_distrib, hv.2, hw.2, add_zero]⟩
  | smul a v _ hv =>
    exact ⟨fun τ => by rw [Pi.smul_apply, hv.1, Pi.smul_apply], by
      simp only [Pi.smul_apply, ← Finset.smul_sum, hv.2, smul_zero]⟩

/-- Mathlib's Dirichlet coordinates omit one place and include local degrees. -/
private def logProjection : (Emb K → ℝ) →ₗ[ℝ] logSpace K where
  toFun v w := w.val.mult * v w.val.embedding.toRatAlgHom
  map_add' _ _ := funext fun _ => mul_add _ _ _
  map_smul' _ _ := funext fun _ => mul_left_comm _ _ _

private lemma logProjection_unitLog (u : (𝓞 K)ˣ) :
    logProjection (unitLog u) = NumberField.Units.logEmbedding K (Additive.ofMul u) := by
  funext w
  change w.val.mult * Real.log ‖w.val.embedding (u : K)‖ = _
  rw [norm_embedding_eq, logEmbedding_component]

private lemma omitted_coordinate {v : Emb K → ℝ} (hv : v ∈ logPlane ℝ (cc • ·)) :
    (w₀ : InfinitePlace K).mult * v w₀.embedding.toRatAlgHom = -∑ w, logProjection v w := by
  have h := hv.2
  rw [sum_by_place hv.1, Fintype.sum_eq_add_sum_subtype_ne _ w₀] at h
  exact eq_neg_of_add_eq_zero_left h

private lemma logProjection_inj {v v' : Emb K → ℝ} (hv : v ∈ logPlane ℝ (cc • ·))
    (hv' : v' ∈ logPlane ℝ (cc • ·)) (h : logProjection v = logProjection v') : v = v' := by
  have hw (w : InfinitePlace K) : v w.embedding.toRatAlgHom = v' w.embedding.toRatAlgHom := by
    apply mul_left_cancel₀ (mult_coe_ne_zero (w := w))
    by_cases he : w = w₀
    · rw [he, omitted_coordinate hv, omitted_coordinate hv', h]
    · exact congrFun h ⟨w, he⟩
  funext τ
  exact (value_at_place hv.1 τ.toRingHom).symm.trans
    ((hw _).trans (value_at_place hv'.1 τ.toRingHom))

/-- Dirichlet's theorem in all embedding coordinates, including real fixed points. -/
theorem mem_span_unitLog_iff (v : Emb K → ℝ) :
    v ∈ Submodule.span ℝ (Set.range unitLog) ↔ v ∈ logPlane ℝ (cc • ·) := by
  refine ⟨span_unitLog_subset, fun hv => ?_⟩
  have h : Submodule.span ℝ (NumberField.Units.unitLattice K : Set (logSpace K)) ≤
      Submodule.map logProjection (Submodule.span ℝ (Set.range unitLog)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, _, rfl⟩
    exact Submodule.mem_map.mpr ⟨unitLog x.toMul, Submodule.subset_span ⟨_, rfl⟩,
      logProjection_unitLog x.toMul⟩
  rw [unitLattice_span_eq_top] at h
  obtain ⟨v', hv', he⟩ := Submodule.mem_map.mp (h (Submodule.mem_top (x := logProjection v)))
  exact logProjection_inj (span_unitLog_subset hv') hv he ▸ hv'

/-- Negative exponents also give algebraic integers: take the power in the unit group first. -/
theorem weightedUnit_isIntegral (n : Emb K → ℤ) (u : (𝓞 K)ˣ) :
    IsIntegral ℤ (∏ τ : Emb K, τ (u : K) ^ n τ) := by
  apply IsIntegral.prod
  intro τ _
  rw [← map_zpow₀, ← NumberField.Units.coe_zpow]
  exact (u ^ n τ).val.isIntegral_coe.map τ

theorem weightedUnit_ne_zero (n : Emb K → ℤ) (u : (𝓞 K)ˣ) :
    (∏ τ : Emb K, τ (u : K) ^ n τ) ≠ 0 :=
  prod_ne_zero_iff.mpr fun τ _ =>
    zpow_ne_zero _ ((map_ne_zero τ).mpr (NumberField.Units.coe_ne_zero u))

/-- In fact the product is a unit of the ring of all algebraic integers. -/
theorem weightedUnit_isUnit (n : Emb K → ℤ) (u : (𝓞 K)ˣ) :
    IsUnit (⟨∏ τ : Emb K, τ (u : K) ^ n τ, weightedUnit_isIntegral n u⟩ :
      integralClosure ℤ ℂ) := by
  have hi : IsIntegral ℤ (∏ τ : Emb K, τ (u : K) ^ n τ)⁻¹ := by
    simpa only [zpow_neg, prod_inv_distrib] using weightedUnit_isIntegral (fun τ => -n τ) u
  exact IsUnit.of_mul_eq_one ⟨_, hi⟩ (Subtype.ext (mul_inv_cancel₀ (weightedUnit_ne_zero n u)))

/-- Kronecker's criterion for an algebraic integer in the ambient complex field. -/
theorem isOfFinOrder_iff_aut_norm_eq_one {z : ℂ} (hz : IsIntegral ℤ z) :
    IsOfFinOrder z ↔ ∀ g : Aut, ‖g z‖ = 1 := by
  refine ⟨fun h g => (g.toAlgHom.toMonoidHom.isOfFinOrder h).norm_eq_one, fun h => ?_⟩
  let x := AdjoinSimple.gen ℚ z
  have : FiniteDimensional ℚ ℚ⟮z⟯ := adjoin.finiteDimensional hz.tower_top
  have : NumberField ℚ⟮z⟯ := NumberField.of_module_finite ℚ _
  have hx : IsIntegral ℤ x := (isIntegral_algebraMap_iff (B := ℂ)).mp hz
  have hn (φ : ℚ⟮z⟯ →+* ℂ) : ‖φ x‖ = 1 := by
    obtain ⟨g, hg⟩ := exists_complex_aut_between ℚ⟮z⟯.val φ.toRatAlgHom
    exact (congrArg (‖·‖) (hg x)).symm.trans (h g)
  obtain ⟨m, hm, he⟩ := Embeddings.pow_eq_one_of_norm_eq_one _ ℂ hx hn
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, ?_⟩
  exact (map_pow ℚ⟮z⟯.val x m).symm.trans ((congrArg ℚ⟮z⟯.val he).trans (map_one _))

private lemma logNorm_weightedUnit (n : Emb K → ℤ) (u : (𝓞 K)ˣ) (g : Aut) :
    Real.log ‖g (∏ τ : Emb K, τ (u : K) ^ n τ)‖ =
      logPairing (fun τ => n (g⁻¹ • τ)) (unitLog u) := by
  rw [map_prod, norm_prod, Real.log_prod]
  · refine Fintype.sum_equiv (MulAction.toPerm g) _ _ fun τ => ?_
    simp only [map_zpow₀, norm_zpow, Real.log_zpow, MulAction.toPerm_apply, inv_smul_smul,
      unitLog, emb_smul_apply]
  · intro τ _
    exact norm_ne_zero_iff.mpr ((map_ne_zero g).mpr (zpow_ne_zero _
      ((map_ne_zero τ).mpr (NumberField.Units.coe_ne_zero u))))

/-- The characters with torsion values on all global units are exactly the solutions of
all pair equations, for the full group of automorphisms of `ℂ` over `ℚ`. -/
theorem allPairSums_iff_isOfFinOrder (n : Emb K → ℤ) :
    AllPairSums cc n ↔ ∀ u : (𝓞 K)ˣ, IsOfFinOrder (∏ τ : Emb K, τ (u : K) ^ n τ) := by
  rw [allPairSums_iff_log_equations cc_mul mem_span_unitLog_iff]
  constructor
  · intro h u
    apply (isOfFinOrder_iff_aut_norm_eq_one (weightedUnit_isIntegral n u)).mpr
    intro g
    apply Real.log_injOn_pos (norm_pos_iff.mpr ((map_ne_zero g).mpr
      (weightedUnit_ne_zero n u))) (Set.mem_Ioi.mpr zero_lt_one)
    rw [logNorm_weightedUnit, Real.log_one]
    exact h g⁻¹ _ ⟨u, rfl⟩
  · rintro h g _ ⟨u, rfl⟩
    have he := (isOfFinOrder_iff_aut_norm_eq_one (weightedUnit_isIntegral n u)).mp (h u) g⁻¹
    simpa only [logNorm_weightedUnit, inv_inv, Real.log_one] using congrArg Real.log he

/-- A nonempty binary weight is either the full norm or a simultaneous half row. -/
theorem isOfFinOrder_indicator_iff {B : Row K} (hB : B.Nonempty) :
    (∀ u : (𝓞 K)ˣ, IsOfFinOrder (∏ τ : Emb K, τ (u : K) ^ indicator B τ)) ↔
      B = Set.univ ∨ HalfRow B := by
  rw [← allPairSums_iff_isOfFinOrder]
  constructor
  · intro h
    by_cases hfull : B = Set.univ
    · exact Or.inl hfull
    obtain ⟨i, hi⟩ := hB
    obtain ⟨j, hj⟩ := (Set.ne_univ_iff_exists_notMem B).mp hfull
    obtain ⟨w, hw⟩ := h.uniform
    have hw1 : w = 1 := by
      have h₁ := hw 1 i
      have h₂ := hw 1 j
      simp only [indicator, ite_eq_left hi, ite_eq_right hj] at h₁ h₂
      split_ifs at h₁ h₂ <;> omega
    right
    intro g τ
    have he := hw g τ
    rw [hw1] at he
    by_cases hτ : τ ∈ B <;> by_cases hc : MulAut.conj g cc • τ ∈ B <;>
      simp [indicator, hτ, hc, -MulAut.conj_apply] at he ⊢
  · rintro (rfl | hB') g
    · exact ⟨2, fun _ => by simp [indicator]⟩
    · exact ⟨1, (hB' g).pair⟩

/-- The row of ones of a nonzero binary weight satisfying the unit test. -/
theorem univ_or_halfRow_of_binary {n : Emb K → ℤ} (hb : ∀ τ, n τ = 0 ∨ n τ = 1) (hn : n ≠ 0)
    (hu : ∀ u : (𝓞 K)ˣ, IsOfFinOrder (∏ τ : Emb K, τ (u : K) ^ n τ)) :
    {τ | n τ = 1} = Set.univ ∨ HalfRow {τ | n τ = 1} := by
  obtain ⟨τ, hτ⟩ := Function.ne_iff.mp hn
  have hB : {τ | n τ = 1}.Nonempty := ⟨τ, (hb τ).resolve_left hτ⟩
  have he : indicator {τ | n τ = 1} = n := by
    funext i
    rcases hb i with hi | hi <;> simp [indicator, hi]
  apply (isOfFinOrder_indicator_iff hB).mp
  rwa [he]

#print axioms mem_span_unitLog_iff
#print axioms weightedUnit_isUnit
#print axioms allPairSums_iff_isOfFinOrder
#print axioms isOfFinOrder_indicator_iff
#print axioms univ_or_halfRow_of_binary

end TorsionFields.Geometry
