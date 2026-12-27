import Research.Geometry.SplitChart
import Mathlib.RingTheory.MvPowerSeries.Derivative

/-! Read a generic tangent on an integral power series ring by the constant
and linear coefficients. Approximation modulo the square of the maximal
ideal produces a unimodular system of actual stalk tests. -/
noncomputable section
namespace TorsionFields.Geometry.ChartTangent
open IsLocalRing MvPowerSeries Rigidity.Chart TangentMatrix
open scoped Classical Matrix

variable {O F J : Type} [CommRing O] [Field F] [Fintype J]
local notation "lc" => MvPowerSeries.coeff

omit [Fintype J] in
lemma coeff_linear_mul (i : J) (f g : MvPowerSeries J O) :
    lc (Finsupp.single i 1) (f * g) = constantCoeff f * lc (Finsupp.single i 1) g +
      constantCoeff g * lc (Finsupp.single i 1) f := by
  have h (u : MvPowerSeries J O) : lc (Finsupp.single i 1) u = constantCoeff (pderiv i u) := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_pderiv]
    simp
  rw [h, h, h, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]

variable (e : O →+* F)

/-- The linear functional on a formal function given by a column of
first-order parameter values. It has no convergence condition. -/
def linear (f : MvPowerSeries J O) : Module.Dual F (J → F) where
  toFun x := (fun j => e (lc (Finsupp.single j 1) f)) ⬝ᵥ x
  map_add' x y := dotProduct_add _ x y
  map_smul' c x := dotProduct_smul c _ x

def firstJet (x : J → F) : Space (C : O →+* MvPowerSeries J O) (e.comp constantCoeff) := by
  refine ⟨fun f => linear e f x, fun f g => ?_, fun f g => ?_, fun r => ?_⟩
  · simp [linear, dotProduct, map_add, add_mul, Finset.sum_add_distrib]
  · simp only [linear, LinearMap.coe_mk, AddHom.coe_mk, dotProduct, coeff_linear_mul,
      RingHom.comp_apply, map_add, map_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum,
      mul_assoc]
  · simp [linear, dotProduct, coeff_C]

abbrev jet (x : J → F) := dualHom (firstJet e x)

@[simp] lemma jet_fst (x : J → F) (f : MvPowerSeries J O) :
    (jet e x f).fst = e (constantCoeff f) := rfl

@[simp] lemma jet_snd (x : J → F) (f : MvPowerSeries J O) :
    (jet e x f).snd = linear e f x := rfl

lemma jet_base (x : J → F) (r : O) : jet e x (C r) = Dual.base F (e r) := by
  apply TrivSqZeroExt.ext
  · rw [jet_fst, constantCoeff_C]; rfl
  · exact (firstJet e x).property.2.2 r

lemma linear_matrix (x : J → F) (f : J → MvPowerSeries J O) (i : J) :
    linear e (f i) x = ((jacobian f).map e *ᵥ x) i := rfl

/-- Formal substitution acts on the generic first jet by its integral Jacobian. -/
lemma jet_subst {G : J → MvPowerSeries J O} (hG : ∀ i, constantCoeff (G i) = 0)
    (x : J → F) (f : MvPowerSeries J O) :
    jet e x (f.subst G) = jet e ((jacobian G).map e *ᵥ x) f := by
  let r := f - C (constantCoeff f)
  have hr : constantCoeff r = 0 := by simp [r]
  have hg := hasSubst_of_constantCoeff_zero hG
  have hc : constantCoeff (f.subst G) = constantCoeff f := by
    have := constantCoeff_subst_eq_zero hg hG hr
    rwa [show r = f - C (constantCoeff f) from rfl, subst_sub hg, subst_C, map_sub,
      constantCoeff_C, sub_eq_zero] at this
  apply TrivSqZeroExt.ext
  · rw [jet_fst, jet_fst, hc]
  · rw [jet_snd, jet_snd]
    change (fun j => e (lc (Finsupp.single j 1) (f.subst G))) ⬝ᵥ x =
      (fun j => e (lc (Finsupp.single j 1) f)) ⬝ᵥ (jacobian G).map e *ᵥ x
    rw [Matrix.dotProduct_mulVec]
    apply congrArg (· ⬝ᵥ x)
    funext j
    have hj := congrArg (fun M : Matrix J J O => M j j)
      (jacobian_subst (F := fun _ => r) (fun _ => hr) hG)
    simp only [jacobian_apply, r, subst_sub hg, subst_C, map_sub, coeff_C,
      Finsupp.single_eq_zero, one_ne_zero, ↓reduceIte, sub_zero, Matrix.mul_apply] at hj
    simp only [hj, map_sum, map_mul, Matrix.vecMul_apply, Matrix.col_apply, dotProduct,
      Matrix.map_apply, jacobian_apply]

section Local
variable [IsLocalRing O]

omit [Fintype J] in
lemma coeff_linear_mem {f : MvPowerSeries J O}
    (h : f ∈ maximalIdeal (MvPowerSeries J O) ^ 2) (j : J) :
    lc (Finsupp.single j 1) f ∈ maximalIdeal O := by
  have hc {u : MvPowerSeries J O} (hu : u ∈ maximalIdeal _) :
      constantCoeff u ∈ maximalIdeal O := by
    rwa [mem_maximalIdeal, mem_nonunits_iff, ← isUnit_iff_constantCoeff, ← mem_nonunits_iff,
      ← mem_maximalIdeal]
  rw [sq] at h
  refine Submodule.mul_induction_on h ?_ ?_
  · intro a ha b hb
    rw [coeff_linear_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (hc ha)) (Ideal.mul_mem_right _ _ (hc hb))
  · intro a b ha hb
    rw [map_add]
    exact Ideal.add_mem _ ha hb

variable [DecidableEq J]

/-- The completion introduces no spurious tangent directions: choose germs
agreeing with the formal parameters modulo the square of the maximal ideal. -/
theorem exists_unimodular_tests {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (φ : AdicCompletion (maximalIdeal A) A ≃+* MvPowerSeries J O) :
    ∃ u : J → A, IsUnit (jacobian fun i => φ (algebraMap A _ (u i))) := by
  choose u hu using fun i : J => Disk.exists_approx 2 (φ.symm (X i))
  let f (i : J) := φ (algebraMap A _ (u i))
  have hr : (jacobian f).map (residue O) = 1 := by
    rw [← jacobian_X (ι := J) (R := ResidueField O)]
    ext i j
    have hm := Ideal.mem_map_of_mem φ.toRingHom (hu i)
    rw [Ideal.map_pow, map_maximalIdeal_of_surjective φ.toRingHom φ.surjective] at hm
    have hx : X i - f i ∈ maximalIdeal (MvPowerSeries J O) ^ 2 := by
      change φ (φ.symm (X i) - algebraMap A _ (u i)) ∈ _ at hm
      rwa [map_sub, RingEquiv.apply_symm_apply] at hm
    have h := (residue_eq_zero_iff _).mpr (coeff_linear_mem hx j)
    rw [map_sub, map_sub, sub_eq_zero] at h
    rw [Matrix.map_apply, jacobian_apply, ← h, jacobian_apply,
      coeff_index_single_X, coeff_index_single_X]
    split <;> simp
  refine ⟨u, (Matrix.isUnit_iff_isUnit_det (jacobian f)).mpr ?_⟩
  rw [← residue_ne_zero_iff_isUnit, RingHom.map_det, RingHom.mapMatrix_apply, hr, Matrix.det_one]
  exact one_ne_zero

omit [IsLocalRing O] in
/-- A second set of centered tests is unimodular if it spans the centered
parts of a unimodular family of functions. -/
theorem unimodular_of_span {f g : J → MvPowerSeries J O} (hf : IsUnit (jacobian f))
    (hg : ∀ j, constantCoeff (g j) = 0)
    (h : ∀ i, f i - C (constantCoeff (f i)) ∈ Ideal.span (Set.range g)) :
    IsUnit (jacobian g) := by
  choose c hc using fun i => Ideal.mem_span_range_iff_exists_fun.mp (h i)
  have he : jacobian f = Matrix.of (fun i j => constantCoeff (c i j)) * jacobian g := by
    ext i j
    have ha := congrArg (lc (Finsupp.single j 1)) (hc i)
    simpa only [map_sum, map_sub, coeff_linear_mul, hg, zero_mul, add_zero, coeff_C,
      Finsupp.single_eq_zero, one_ne_zero, ↓reduceIte, sub_zero, Matrix.mul_apply,
      Matrix.of_apply, jacobian_apply] using ha.symm
  rw [he, Matrix.isUnit_iff_isUnit_det, Matrix.det_mul, IsUnit.mul_iff] at hf
  exact (Matrix.isUnit_iff_isUnit_det _).mpr hf.2

end Local

#print axioms jet_subst
#print axioms exists_unimodular_tests
#print axioms unimodular_of_span
end TorsionFields.Geometry.ChartTangent
