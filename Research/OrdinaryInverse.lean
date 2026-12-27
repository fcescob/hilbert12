import Research.Chart
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! At the origin, the Jacobian of formal substitution is a matrix product.
Over any commutative ring a unit Jacobian gives a two-sided integral inverse. -/

namespace TorsionFields.Rigidity.Chart

open MvPowerSeries

noncomputable section

variable {ι R : Type*} [CommRing R] {F G : ι → MvPowerSeries ι R}

/-- The matrix of linear coefficients; the output coordinate indexes the row. -/
def jacobian (F : ι → MvPowerSeries ι R) : Matrix ι ι R :=
  Matrix.of fun i j => coeff (Finsupp.single j 1) (F i)

theorem jacobian_apply (F : ι → MvPowerSeries ι R) (i j : ι) :
    jacobian F i j = coeff (Finsupp.single j 1) (F i) := rfl

theorem jacobian_map {S : Type*} [CommRing S] (φ : R →+* S) (F : ι → MvPowerSeries ι R) :
    jacobian (fun i => (F i).map φ) = (jacobian F).map φ := rfl

private theorem degree_one {d : ι →₀ ℕ} (h : d.degree = 1) : ∃ i, d = Finsupp.single i 1 := by
  have hd : d ≠ 0 := by intro he; simp [he] at h
  obtain ⟨i, hi⟩ := d.support_nonempty_iff.mpr hd
  obtain ⟨e, rfl⟩ := le_iff_exists_add'.mp
    (show Finsupp.single i 1 ≤ d by simpa [Nat.one_le_iff_ne_zero] using hi)
  simp only [map_add, Finsupp.degree_single, Nat.add_eq_right, Finsupp.degree_eq_zero_iff] at h
  exact ⟨i, by rw [h, zero_add]⟩

variable [Fintype ι]

/-- The substitution `X ↦ AX`. -/
def linearSubst (A : Matrix ι ι R) (i : ι) : MvPowerSeries ι R := ∑ j, A i j • X j

theorem constantCoeff_linearSubst (A : Matrix ι ι R) (i : ι) :
    constantCoeff (linearSubst A i) = 0 := by simp [linearSubst, map_sum]

theorem hasSubst_linearSubst (A : Matrix ι ι R) : HasSubst (linearSubst A) :=
  hasSubst_of_constantCoeff_zero (constantCoeff_linearSubst A)

theorem linearSubst_subst (A : Matrix ι ι R) (hG : HasSubst G) (i : ι) :
    (linearSubst A i).subst G = ∑ j, A i j • G j := by
  rw [linearSubst, ← substAlgHom_apply hG, map_sum]
  simp only [map_smul, substAlgHom_X hG]

theorem linearSubst_mul (A B : Matrix ι ι R) (i : ι) :
    (linearSubst A i).subst (linearSubst B) = linearSubst (A * B) i := by
  rw [linearSubst_subst A (hasSubst_linearSubst B)]
  simp only [linearSubst, Matrix.mul_apply, Finset.smul_sum, Finset.sum_smul, mul_smul]
  rw [Finset.sum_comm]

theorem jacobian_linearSubst (A : Matrix ι ι R) : jacobian (linearSubst A) = A := by
  classical
  ext i j
  simp [jacobian_apply, linearSubst, map_sum, coeff_index_single_X]

theorem homogeneousComponent_one (F : ι → MvPowerSeries ι R) (i : ι) :
    homogeneousComponent 1 (F i) = linearSubst (jacobian F) i := by
  classical
  ext d
  rw [coeff_homogeneousComponent]
  split
  · obtain ⟨j, rfl⟩ := degree_one ‹_›
    exact (congrArg (fun A => A i j) (jacobian_linearSubst (jacobian F))).symm
  · have hd (j : ι) : d ≠ Finsupp.single j 1 := by
      rintro rfl; simp_all only [Finsupp.degree_single, not_true_eq_false]
    simp [linearSubst, map_sum, coeff_X, hd]

private theorem remainder_order (hF : ∀ i, constantCoeff (F i) = 0) (i : ι) :
    ↑(2 : ℕ) ≤ (F i - linearSubst (jacobian F) i).order := by
  apply nat_le_order
  intro d hd
  rw [map_sub, sub_eq_zero]
  rcases (show d.degree = 0 ∨ d.degree = 1 by omega) with hz | ho
  · rw [(Finsupp.degree_eq_zero_iff d).mp hz, coeff_zero_eq_constantCoeff_apply,
      coeff_zero_eq_constantCoeff_apply, hF, constantCoeff_linearSubst]
  · rw [← homogeneousComponent_one, coeff_homogeneousComponent, ite_eq_left ho]

/-- Chain rule for formal maps fixing the origin, with composition in geometric order. -/
theorem jacobian_subst (hF : ∀ i, constantCoeff (F i) = 0)
    (hG : ∀ i, constantCoeff (G i) = 0) :
    jacobian (fun i => (F i).subst G) = jacobian F * jacobian G := by
  have hg := hasSubst_of_constantCoeff_zero hG
  ext i j
  let r := F i - linearSubst (jacobian F) i
  have ho : (1 : ℕ∞) ≤ ⨅ k, (G k).order :=
    le_iInf fun k => one_le_order_iff_constCoeff_eq_zero.mpr (hG k)
  have hr : ↑(2 : ℕ) ≤ (r.subst G).order := calc
    _ ≤ r.order := remainder_order hF i
    _ = 1 * r.order := (one_mul _).symm
    _ ≤ _ := (mul_le_mul_left ho r.order).trans (le_order_subst hg r)
  have h := coeff_of_lt_order (d := Finsupp.single j 1)
    ((Nat.cast_lt.mpr (show (Finsupp.single j 1).degree < 2 by simp)).trans_le hr)
  dsimp only [r] at h
  rw [subst_sub hg, map_sub, sub_eq_zero, linearSubst_subst _ hg, map_sum] at h
  simpa only [jacobian_apply, Matrix.mul_apply, coeff_smul] using h

variable [DecidableEq ι]

theorem linearSubst_one : linearSubst (1 : Matrix ι ι R) = X := by
  funext i
  simp [linearSubst, Matrix.one_apply]

theorem jacobian_X : jacobian (X : ι → MvPowerSeries ι R) = 1 := by
  rw [← linearSubst_one, jacobian_linearSubst]

theorem tangent_iff_jacobian {p : ℕ} (hF : ∀ i, constantCoeff (F i) = 0) :
    Tangent p F ↔ jacobian F = p • (1 : Matrix ι ι R) := by
  constructor
  · intro ht
    ext i j
    have h := congrArg (coeff (Finsupp.single j 1)) (ht.linear i)
    simpa only [coeff_homogeneousComponent, Finsupp.degree_single, ↓reduceIte,
      coeff_smul, coeff_index_single_X, Matrix.smul_apply, Matrix.one_apply,
      nsmul_eq_mul, jacobian_apply, eq_comm (a := j)] using h
  · intro hj
    refine ⟨hF, fun i => ?_⟩
    rw [homogeneousComponent_one, hj]
    simp [linearSubst, Matrix.smul_apply, Matrix.one_apply, nsmul_eq_mul]

end

section Inverse

variable {ι R : Type*} [CommRing R] {F : ι → MvPowerSeries ι R}

/-- Substitution by a map tangent to the identity is bijective. Each coefficient of
its preimage is forced by the required output and the strictly lower input jet. -/
theorem Tangent.existsUnique_preimage [Finite ι] (hF : Tangent 1 F) (g : MvPowerSeries ι R) :
    ∃! f : MvPowerSeries ι R, f.subst F = g := by
  let step (d : ι →₀ ℕ) (u : MvPowerSeries ι R) := coeff d g - coeff d (u.subst F)
  apply (existsUnique_congr _).mpr (existsUnique_series step)
  intro f
  rw [MvPowerSeries.ext_iff]
  apply forall_congr'
  intro d
  have h := hF.coeff_subst d (f - below d f) (by
    intro e he; rw [map_sub, coeff_below, ite_eq_left he, sub_self])
  rw [subst_sub (hasSubst_of_constantCoeff_zero hF.constant), map_sub, map_sub,
    coeff_below, ite_eq_right (lt_irrefl _), sub_zero, Nat.cast_one, one_pow, one_mul] at h
  dsimp only [step]
  rw [← h, sub_left_inj]

theorem Tangent.exists_inverse [Finite ι] (hF : Tangent 1 F) :
    ∃ K : ι → MvPowerSeries ι R, (∀ i, constantCoeff (K i) = 0) ∧
      (∀ i, (F i).subst K = X i) ∧ (∀ i, (K i).subst F = X i) := by
  choose K hK using fun i => (hF.existsUnique_preimage (X i)).exists
  have hz (i : ι) : constantCoeff (K i) = 0 := by
    have h := hF.coeff_subst 0 (K i) (by simp)
    simpa [hK] using h.symm
  refine ⟨K, hz, fun i => ?_, hK⟩
  have hf := hasSubst_of_constantCoeff_zero hF.constant
  apply (hF.existsUnique_preimage (F i)).unique _ (subst_X hf i)
  rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hz) hf, funext hK, subst_self]
  rfl

variable [Fintype ι] [DecidableEq ι]

/-- Formal inverse function theorem at zero, without any field or completeness assumption. -/
theorem exists_inverse (hF : ∀ i, constantCoeff (F i) = 0) (hJ : IsUnit (jacobian F)) :
    ∃ K : ι → MvPowerSeries ι R, (∀ i, constantCoeff (K i) = 0) ∧
      jacobian K = (jacobian F)⁻¹ ∧
      (∀ i, (F i).subst K = X i) ∧ (∀ i, (K i).subst F = X i) := by
  let B := jacobian F
  have hu : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det _).mp hJ
  have hf := hasSubst_of_constantCoeff_zero hF
  let G := fun i => (linearSubst B⁻¹ i).subst F
  have hg (i : ι) : constantCoeff (G i) = 0 :=
    constantCoeff_subst_eq_zero hf hF (constantCoeff_linearSubst B⁻¹ i)
  have ht : Tangent 1 G := by
    rw [tangent_iff_jacobian hg, one_smul]
    dsimp only [G]
    rw [jacobian_subst (constantCoeff_linearSubst _) hF, jacobian_linearSubst]
    exact B.nonsing_inv_mul hu
  obtain ⟨L, hL, hGL, hLG⟩ := ht.exists_inverse
  have hl := hasSubst_of_constantCoeff_zero hL
  have hb := hasSubst_linearSubst B⁻¹
  let K := fun i => (L i).subst (linearSubst B⁻¹)
  have hk (i : ι) : constantCoeff (K i) = 0 :=
    constantCoeff_subst_eq_zero hb (constantCoeff_linearSubst _) (hL i)
  have hKF (i : ι) : (K i).subst F = X i := by
    dsimp only [K]
    rw [subst_comp_subst_apply hb hf]
    exact hLG i
  refine ⟨K, hk, ?_, ?_, hKF⟩
  · have h := jacobian_subst hk hF
    rw [funext hKF, jacobian_X] at h
    exact (B.mul_nonsing_inv_cancel_right _ hu).symm.trans (by rw [← h, one_mul])
  · have hBG (i : ι) : (linearSubst B i).subst G = F i := by
      dsimp only [G]
      rw [← subst_comp_subst_apply hb hf, linearSubst_mul, B.mul_nonsing_inv hu,
        linearSubst_one, subst_X hf]
    intro i
    have hFL : (F i).subst L = linearSubst B i := by
      rw [← hBG i, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hg) hl,
        funext hGL, subst_self]
      rfl
    dsimp only [K]
    rw [← subst_comp_subst_apply hl hb, hFL, linearSubst_mul, B.mul_nonsing_inv hu,
      linearSubst_one]

end Inverse

end TorsionFields.Rigidity.Chart
