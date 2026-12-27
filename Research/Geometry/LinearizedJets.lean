import Research.Geometry.LinearizedJetsCore
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Instances.Matrix

/-! Change of place for commuting formal returns. Every jet of a pullback
is a polynomial over the original field in the entries of the Jacobian.
Only this polynomial is evaluated in the target completion. -/
noncomputable section
namespace TorsionFields.Geometry.LinearizedJets
open MvPowerSeries Rigidity.Chart

variable {ι D : Type*} [Field D] [Fintype ι] [DecidableEq ι]
  {F : ι → MvPowerSeries ι D} {a : ι → D}

/-- A single polynomial works for *all* origin-preserving maps in the
centralizer of `F`. Taking `f = X j` gives the coordinate jets. -/
theorem polynomial_jet (hF : ∀ j, constantCoeff (F j) = 0)
    (hJ : jacobian F = Matrix.diagonal a) (hn : Nonresonant a)
    (f : MvPowerSeries ι D) (d : ι →₀ ℕ) :
    ∃ P : MvPolynomial (ι × ι) D, ∀ H : ι → MvPowerSeries ι D,
      (∀ j, constantCoeff (H j) = 0) → (∀ j, (H j).subst F = (F j).subst H) →
        coeff d (f.subst H) = MvPolynomial.eval (fun p => jacobian H p.1 p.2) P := by
  obtain ⟨G, ⟨hG, hI, he⟩, _⟩ := existsUnique_linearizer hF hJ hn
  have ht : Tangent 1 G := (tangent_iff_jacobian hG).mpr (by rw [one_smul, hI])
  obtain ⟨K, hK, _, hKG⟩ := ht.exists_inverse
  let A (j : ι) : MvPowerSeries ι (MvPolynomial (ι × ι) D) :=
    ∑ k, (MvPolynomial.X (j, k) : MvPolynomial (ι × ι) D) • (G k).map MvPolynomial.C
  have hA : HasSubst A := hasSubst_of_constantCoeff_zero (by
    intro j; simp [A, map_sum, hG])
  refine ⟨coeff d (((f.subst K).map (MvPolynomial.C (σ := ι × ι))).subst A), ?_⟩
  intro H hH hc
  let ev := MvPolynomial.eval (fun p : ι × ι => jacobian H p.1 p.2)
  have hev : ev.comp MvPolynomial.C = RingHom.id D := MvPolynomial.eval₂Hom_comp_C _ _
  have hAG (j : ι) : (A j).map ev = (G j).subst H := by
    rw [linearizer_equivariant hF hJ hn hG hI he hH hc]
    simp only [A, smul_eq_C_mul, map_sum, map_mul, map_C, map_map, hev, MvPowerSeries.map_id,
      RingHom.id_apply]
    simp only [ev, MvPolynomial.eval_X]
  have hgs := hasSubst_of_constantCoeff_zero hG
  rw [← coeff_map ev, map_subst hA, map_map, hev, MvPowerSeries.map_id, RingHom.id_apply,
    funext hAG, ← subst_comp_subst_apply hgs (hasSubst_of_constantCoeff_zero hH),
    subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hK) hgs, funext hKG, subst_self]
  rfl

open Filter Topology

variable {I E : Type*} {l : Filter I} {H : I → ι → MvPowerSeries ι D}
  [CommRing E] [TopologicalSpace E] [IsTopologicalRing E]

/-- Coefficientwise convergence for every pullback, at any selected target
`φ`. Neither continuity of `φ` nor a topology on `D` is required. -/
theorem tendsto_subst (hF : ∀ j, constantCoeff (F j) = 0)
    (hJ : jacobian F = Matrix.diagonal a) (hn : Nonresonant a) (φ : D →+* E)
    (hH : ∀ᶠ i in l, ∀ j, constantCoeff (H i j) = 0)
    (hc : ∀ᶠ i in l, ∀ j, (H i j).subst F = (F j).subst (H i))
    (hl : Tendsto (fun i => (jacobian (H i)).map φ) l (𝓝 1))
    (f : MvPowerSeries ι D) (d : ι →₀ ℕ) :
    Tendsto (fun i => φ (coeff d (f.subst (H i)))) l (𝓝 (φ (coeff d f))) := by
  obtain ⟨P, hp⟩ := polynomial_jet hF hJ hn f d
  let Q (A : Matrix ι ι E) := MvPolynomial.eval (fun p => A p.1 p.2) (P.map φ)
  have hQ : Continuous Q := (MvPolynomial.continuous_eval _).comp
    (continuous_pi fun p => continuous_id.matrix_elem p.1 p.2)
  have hq (B : ι → MvPowerSeries ι D) (hB : ∀ j, constantCoeff (B j) = 0)
      (h : ∀ j, (B j).subst F = (F j).subst B) :
      φ (coeff d (f.subst B)) = Q ((jacobian B).map φ) := by
    rw [hp B hB h, MvPolynomial.map_eval]; rfl
  have hx := hq X constantCoeff_X (fun j => by
    rw [subst_X (hasSubst_of_constantCoeff_zero hF), subst_self]; rfl)
  rw [subst_self, id_eq, jacobian_X, Matrix.map_one _ (map_zero φ) (map_one φ)] at hx
  rw [hx]
  apply ((hQ.tendsto 1).comp hl).congr'
  filter_upwards [hH, hc] with i hi hi'
  exact (hq (H i) hi hi').symm

/-- The selected-place convergence of the coordinate jets. The source
valuation is used only to establish algebraic nonresonance. -/
theorem tendsto_coeff_of_valuation {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation D Γ) {q : Γ} (hq : 0 < q) (hq' : q < 1)
    (ha : ∀ j, v (a j) = q) (hF : ∀ j, constantCoeff (F j) = 0)
    (hJ : jacobian F = Matrix.diagonal a) (φ : D →+* E)
    (hH : ∀ᶠ i in l, ∀ j, constantCoeff (H i j) = 0)
    (hc : ∀ᶠ i in l, ∀ j, (H i j).subst F = (F j).subst (H i))
    (hl : Tendsto (fun i => (jacobian (H i)).map φ) l (𝓝 1))
    (j : ι) (d : ι →₀ ℕ) :
    Tendsto (fun i => φ (coeff d (H i j))) l (𝓝 (φ (coeff d (X j)))) := by
  apply (tendsto_subst hF hJ (nonresonant_of_valuation v hq hq' ha) φ hH hc hl (X j) d).congr'
  filter_upwards [hH] with i hi
  rw [subst_X (hasSubst_of_constantCoeff_zero hi)]

/-- A fixed algebraic eigenframe carries convergence of its eigenvalues
into matrix convergence, even at a place where the frame is not integral. -/
theorem tendsto_jacobian_of_eigenvalues (φ : D →+* E) (B : (Matrix ι ι D)ˣ)
    {b : I → ι → D} (hB : ∀ᶠ i in l, jacobian (H i) * B.val = B.val * Matrix.diagonal (b i))
    (hb : ∀ j, Tendsto (fun i => φ (b i j)) l (𝓝 1)) :
    Tendsto (fun i => (jacobian (H i)).map φ) l (𝓝 1) := by
  let T (x : ι → E) := B.val.map φ * Matrix.diagonal x * B⁻¹.val.map φ
  have ht : Continuous T := (continuous_const.matrix_mul continuous_id.matrix_diagonal).matrix_mul
    continuous_const
  have ho : T (fun _ => 1) = 1 := by
    dsimp only [T]
    rw [Matrix.diagonal_one, mul_one, ← Matrix.map_mul, B.mul_inv,
      Matrix.map_one _ (map_zero φ) (map_one φ)]
  have hx : Tendsto (fun i j => φ (b i j)) l (𝓝 (fun _ => 1)) := tendsto_pi_nhds.mpr hb
  rw [← ho]
  apply ((ht.tendsto _).comp hx).congr'
  filter_upwards [hB] with i hi
  have hm : Matrix.diagonal (fun j => φ (b i j)) = (Matrix.diagonal (b i)).map φ := by
    ext j k
    simp [Matrix.diagonal_apply, apply_ite φ]
  change T (fun j => φ (b i j)) = _
  dsimp only [T]
  rw [hm, ← Matrix.map_mul, ← hi, ← Matrix.map_mul, mul_assoc, B.mul_inv, mul_one]

open NumberField IsDedekindDomain

/-- For a number field, one ordinary place `v` suffices for convergence at
every target `w` where the differentials converge to the identity. -/
theorem tendsto_adic [NumberField D] (v w : HeightOneSpectrum (𝓞 D))
    {r : ℤ} (hr : 0 < r) (ha : ∀ j, v.valuation D (a j) = WithZero.exp (-r))
    (hF : ∀ j, constantCoeff (F j) = 0) (hJ : jacobian F = Matrix.diagonal a)
    (hH : ∀ᶠ i in l, ∀ j, constantCoeff (H i j) = 0)
    (hc : ∀ᶠ i in l, ∀ j, (H i j).subst F = (F j).subst (H i))
    (hl : Tendsto (fun i => (jacobian (H i)).map (algebraMap D (w.adicCompletion D))) l (𝓝 1))
    (j : ι) (d : ι →₀ ℕ) :
    Tendsto (fun i => algebraMap D (w.adicCompletion D) (coeff d (H i j))) l
      (𝓝 (algebraMap D (w.adicCompletion D) (coeff d (X j)))) :=
  tendsto_coeff_of_valuation (v.valuation D) WithZero.exp_pos
    (by rw [← WithZero.exp_zero, WithZero.exp_lt_exp, neg_lt_zero]; exact hr) ha hF hJ
    (algebraMap D (w.adicCompletion D)) hH hc hl j d

#print axioms polynomial_jet
#print axioms tendsto_subst
#print axioms tendsto_coeff_of_valuation
#print axioms tendsto_jacobian_of_eigenvalues
#print axioms tendsto_adic
end TorsionFields.Geometry.LinearizedJets
