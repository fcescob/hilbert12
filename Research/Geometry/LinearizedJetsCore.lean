import Research.OrdinaryInverse
import Mathlib.RingTheory.Valuation.Basic

/-! Formal linearization in an algebraic eigenframe. The recursion and the
linearizer live over the coefficient field, with no topology on that field. -/
noncomputable section
namespace TorsionFields.Geometry.LinearizedJets
open MvPowerSeries Rigidity.Chart

variable {ι D : Type*} [Field D] {a : ι → D}

/-- The eigenvalue on a monomial of exponent `d` is different from every
linear eigenvalue as soon as the monomial has degree at least two. -/
def Nonresonant (a : ι → D) : Prop :=
  ∀ (j : ι) (d : ι →₀ ℕ), 2 ≤ d.degree → a j ≠ d.prod (fun k n => a k ^ n)

/-- In multiplicative notation a common finite, strictly positive additive
valuation means a common value `q` strictly between zero and one. -/
theorem nonresonant_of_valuation {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation D Γ) {q : Γ} (hq : 0 < q) (hq' : q < 1)
    (ha : ∀ j, v (a j) = q) : Nonresonant a := by
  intro j d hd he
  have h := congrArg v he
  simp only [ha, Finsupp.prod, map_prod, map_pow, Finset.prod_pow_eq_pow_sum] at h
  exact (pow_lt_self_of_lt_one₀ hq hq' hd).ne h.symm

variable [Fintype ι] [DecidableEq ι] {F G H : ι → MvPowerSeries ι D}

private lemma initial (hF : ∀ j, constantCoeff (F j) = 0)
    (hJ : jacobian F = Matrix.diagonal a) (d : ι →₀ ℕ) :
    ↑d.degree ≤ (d.prod fun i n => F i ^ n).order ∧
    homogeneousComponent d.degree (d.prod fun i n => F i ^ n) =
      monomial d (d.prod fun i n => a i ^ n) := by
  generalize he : d.degree = n
  induction n generalizing d with
  | zero =>
    rw [(Finsupp.degree_eq_zero_iff d).mp he]
    simp only [Finsupp.prod_zero_index, Nat.cast_zero, zero_le, monomial_zero_one, true_and]
    ext e
    by_cases h : e = 0 <;> simp [coeff_homogeneousComponent, Finsupp.degree_eq_zero_iff, coeff_one, h]
  | succ n ih =>
    have hne : d ≠ 0 := by intro h; simp [h] at he
    obtain ⟨i, hi⟩ := d.support_nonempty_iff.mpr hne
    obtain ⟨e, rfl⟩ := le_iff_exists_add'.mp
      (show Finsupp.single i 1 ≤ d by simpa [Nat.one_le_iff_ne_zero] using hi)
    simp only [map_add, Finsupp.degree_single, Nat.add_right_cancel_iff] at he
    obtain ⟨ho, hl⟩ := ih e he
    have ho' : ↑(1 : ℕ) ≤ (F i).order := by
      rw [Nat.cast_one, one_le_order_iff_constCoeff_eq_zero, hF]
    have hl' : homogeneousComponent 1 (F i) = a i • X i := by
      rw [homogeneousComponent_one, hJ]
      simp [linearSubst, Matrix.diagonal_apply]
    simp only [Finsupp.prod_add_index' (h := fun j k => F j ^ k) (fun _ => pow_zero _)
        (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_add_index' (h := fun j k => a j ^ k) (fun _ => pow_zero _)
        (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (a := i) (h := fun j k => F j ^ k) (pow_zero _),
      Finsupp.prod_single_index (a := i) (h := fun j k => a j ^ k) (pow_zero _), pow_one]
    constructor
    · rw [Nat.cast_add]
      exact (add_le_add ho ho').trans le_order_mul
    · rw [homogeneousComponent_mul_of_le_order ho ho', hl, hl', X_def, ← map_smul,
        smul_eq_mul, mul_one, monomial_mul_monomial]

/-- Diagonal action on the associated graded, including when some of the
linear eigenvalues coincide. -/
lemma coeff_subst_initial (hF : ∀ j, constantCoeff (F j) = 0)
    (hJ : jacobian F = Matrix.diagonal a) (d : ι →₀ ℕ) (f : MvPowerSeries ι D)
    (hf : ∀ e : ι →₀ ℕ, e.degree < d.degree → coeff e f = 0) :
    coeff d (f.subst F) = (d.prod fun i n => a i ^ n) * coeff d f := by
  rw [coeff_subst (hasSubst_of_constantCoeff_zero hF), finsum_eq_single _ d]
  · have h := congrArg (coeff d) (initial hF hJ d).2
    rw [coeff_homogeneousComponent, ite_eq_left rfl, coeff_monomial_same] at h
    rw [h, smul_eq_mul, mul_comm]
  intro e he
  rcases lt_trichotomy e.degree d.degree with h | h | h
  · rw [hf _ h, zero_smul]
  · have h' := congrArg (coeff d) (initial hF hJ e).2
    rw [coeff_homogeneousComponent, ite_eq_left h.symm, coeff_monomial_ne (Ne.symm he)] at h'
    rw [h', smul_zero]
  · rw [coeff_of_lt_order ((Nat.cast_lt.mpr h).trans_le (initial hF hJ e).1), smul_zero]

/-- Solving the scalar Schröder equation with a prescribed left eigenvector.
At degree `d` only coefficients of strictly smaller degree enter the numerator. -/
theorem existsUnique_eigenseries (hF : ∀ j, constantCoeff (F j) = 0)
    (hJ : jacobian F = Matrix.diagonal a) (hn : Nonresonant a) (j : ι)
    (b : ι → D) (hb : ∀ k, b k * a k = a j * b k) :
    ∃! f : MvPowerSeries ι D, constantCoeff f = 0 ∧
      (∀ k, coeff (Finsupp.single k 1) f = b k) ∧ f.subst F = a j • f := by
  let step (d : ι →₀ ℕ) (g : MvPowerSeries ι D) :=
    if 2 ≤ d.degree then coeff d (g.subst F) / (a j - d.prod fun k n => a k ^ n)
    else d.sum fun k n => n • b k
  have high (f : MvPowerSeries ι D) (d : ι →₀ ℕ) (hd : 2 ≤ d.degree) :
      coeff d (f.subst F) = coeff d (a j • f) ↔ coeff d f = step d (below d f) := by
    have h := coeff_subst_initial hF hJ d (f - below d f) (by
      intro e he; rw [map_sub, coeff_below, ite_eq_left he, sub_self])
    rw [subst_sub (hasSubst_of_constantCoeff_zero hF), map_sub, map_sub, coeff_below,
      ite_eq_right (lt_irrefl _), sub_zero] at h
    dsimp only [step]
    rw [ite_eq_left hd, eq_div_iff (sub_ne_zero.mpr (hn j d hd)), mul_comm (coeff d f),
      sub_mul, coeff_smul, ← h, sub_eq_iff_eq_add', sub_add_cancel, eq_comm]
  apply (existsUnique_congr _).mpr (existsUnique_series step)
  intro f
  constructor
  · rintro ⟨hz, hl, hf⟩ d
    rcases (show d.degree = 0 ∨ d.degree = 1 ∨ 2 ≤ d.degree by omega) with h | h | h
    · rw [(Finsupp.degree_eq_zero_iff d).mp h]
      simp [step, hz]
    · have hmem : d ∈ Set.range (fun k : ι => Finsupp.single k 1) := by
        rw [Finsupp.range_single_one]; exact h
      obtain ⟨k, rfl⟩ := hmem
      simp [step, hl]
    · exact (high f d h).mp (congrArg (coeff d) hf)
  · intro h
    have hz : constantCoeff f = 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply, h]; simp [step]
    have hl (k : ι) : coeff (Finsupp.single k 1) f = b k := by rw [h]; simp [step]
    refine ⟨hz, hl, ?_⟩
    ext d
    rcases (show d.degree = 0 ∨ d.degree = 1 ∨ 2 ≤ d.degree by omega) with hd | hd | hd
    · rw [(Finsupp.degree_eq_zero_iff d).mp hd, coeff_smul, coeff_zero_eq_constantCoeff_apply,
        constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero hF) hF hz,
        coeff_zero_eq_constantCoeff_apply, hz, mul_zero]
    · have hmem : d ∈ Set.range (fun k : ι => Finsupp.single k 1) := by
        rw [Finsupp.range_single_one]; exact hd
      obtain ⟨k, rfl⟩ := hmem
      rw [coeff_subst_initial hF hJ _ _ (by
        intro e he
        rw [Finsupp.degree_single] at he
        rw [(Finsupp.degree_eq_zero_iff e).mp (Nat.lt_one_iff.mp he)]
        exact hz), coeff_smul, hl, Finsupp.prod_single_index (h := fun i n => a i ^ n)
          (pow_zero _), pow_one, mul_comm (a k), hb]
    · exact (high f d hd).mpr (h d)

/-- The normalized formal linearizer exists uniquely over `D` itself. -/
theorem existsUnique_linearizer (hF : ∀ j, constantCoeff (F j) = 0)
    (hJ : jacobian F = Matrix.diagonal a) (hn : Nonresonant a) :
    ∃! G : ι → MvPowerSeries ι D, (∀ j, constantCoeff (G j) = 0) ∧ jacobian G = 1 ∧
      ∀ j, (G j).subst F = a j • G j := by
  have ex (j : ι) := existsUnique_eigenseries hF hJ hn j ((1 : Matrix ι ι D) j) (by
    intro k; by_cases h : j = k <;> simp [Matrix.one_apply, h])
  choose G hG using fun j => (ex j).exists
  refine ⟨G, ⟨fun j => (hG j).1, Matrix.ext fun j k => (hG j).2.1 k,
    fun j => (hG j).2.2⟩, ?_⟩
  rintro L ⟨hz, hl, he⟩
  funext j
  exact (ex j).unique ⟨hz j, fun k => congrFun (congrFun hl j) k, he j⟩ (hG j)

/-- In these same parameters every commuting series is exactly its Jacobian.
No invertibility or diagonalizability of the commuting series is needed. -/
theorem linearizer_equivariant (hF : ∀ j, constantCoeff (F j) = 0)
    (hJ : jacobian F = Matrix.diagonal a) (hn : Nonresonant a)
    (hG : ∀ j, constantCoeff (G j) = 0) (hI : jacobian G = 1)
    (he : ∀ j, (G j).subst F = a j • G j) (hH : ∀ j, constantCoeff (H j) = 0)
    (hc : ∀ j, (H j).subst F = (F j).subst H) (j : ι) :
    (G j).subst H = ∑ k, jacobian H j k • G k := by
  have hs := hasSubst_of_constantCoeff_zero hF
  have ht := hasSubst_of_constantCoeff_zero hH
  have hA : jacobian H * Matrix.diagonal a = Matrix.diagonal a * jacobian H := by
    rw [← hJ, ← jacobian_subst hH hF, ← jacobian_subst hF hH, funext hc]
  have hb (k : ι) : jacobian H j k * a k = a j * jacobian H j k := by
    rw [← Matrix.mul_diagonal, ← Matrix.diagonal_mul, hA]
  apply (existsUnique_eigenseries hF hJ hn j (jacobian H j) hb).unique
  · refine ⟨constantCoeff_subst_eq_zero ht hH (hG j), ?_, ?_⟩
    · have h := jacobian_subst hG hH
      rw [hI, one_mul] at h
      exact fun k => congrFun (congrFun h j) k
    · rw [subst_comp_subst_apply ht hs, funext hc, ← subst_comp_subst_apply hs ht, he,
        subst_smul ht]
  · refine ⟨by simp [map_sum, hG], ?_, ?_⟩
    · intro k
      simp only [map_sum, coeff_smul, ← jacobian_apply, hI, Matrix.one_apply]
      simp
    · rw [← substAlgHom_apply hs, map_sum, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [map_smul, substAlgHom_apply, he, ← mul_smul, hb, mul_smul]

#print axioms nonresonant_of_valuation
#print axioms existsUnique_linearizer
#print axioms linearizer_equivariant
end TorsionFields.Geometry.LinearizedJets
