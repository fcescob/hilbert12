import Mathlib.Algebra.Algebra.Rat
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Rational rigidity of wide logarithm matrices, conditional on the
Waldschmidt–Masser zero-block theorem. No property of a logarithm is assumed
apart from that explicit input on its rational space of values. -/

namespace TorsionFields.Rigidity

open Matrix Module

noncomputable section

variable {F : Type*} [Field F] [CharZero F] {m d n k : ℕ}

/-- The input of Waldschmidt–Masser (arXiv:2303.02037v1, Theorem 5.1),
for a fixed rational subspace `L` of the scalar field. In the p-adic application
`L` is the space of p-adic logarithms of algebraic numbers. The subspaces `U,V`
are the spans of the selected rows and columns of the rational changes of basis;
conversely bases of `U,V` extend to such changes of basis. Both strict numerical
inequalities are written with denominators cleared. -/
def WaldschmidtMasser (L : Submodule ℚ F) : Prop :=
  ∀ {m n : ℕ} (X : Matrix (Fin m) (Fin n) F), 0 < m → 0 < n →
    (∀ i j, X i j ∈ L) → X.rank * (m + n) < m * n →
    ∃ (U : Submodule ℚ (Fin m → ℚ)) (V : Submodule ℚ (Fin n → ℚ)),
      m * n < finrank ℚ U * n + m * finrank ℚ V ∧
      ∀ u ∈ U, ∀ v ∈ V, ∑ i, u i • (∑ j, v j • X i j) = 0

/-- Joint independence, not merely independence within each row or column. -/
abbrev IndependentEntries (X : Matrix (Fin d) (Fin n) F) : Prop :=
  LinearIndependent ℚ (fun p : Fin d × Fin n => X p.1 p.2)

/-- Take the rational column combinations prescribed by `v`. -/
def rationalColumns (X : Matrix (Fin d) (Fin n) F) (v : Fin k → Fin n → ℚ) :
    Matrix (Fin d) (Fin k) F :=
  Matrix.of fun i t => ∑ j, v t j • X i j

variable {L : Submodule ℚ F} {X : Matrix (Fin d) (Fin n) F}
  {v : Fin k → Fin n → ℚ}

theorem rationalColumns_mem (hL : ∀ i j, X i j ∈ L) (v : Fin k → Fin n → ℚ) (i t) :
    rationalColumns X v i t ∈ L := by
  rw [rationalColumns, Matrix.of_apply]
  exact L.sum_mem fun j _ => L.smul_mem (v t j) (hL i j)

/-- A rational relation on the compressed entries expands to one on the original
entries. Its coefficients vanish separately on each row of the direction matrix. -/
theorem IndependentEntries.compress (hX : IndependentEntries X)
    (hv : LinearIndependent ℚ v) : IndependentEntries (rationalColumns X v) := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha p
  let b := fun q : Fin d × Fin n => ∑ t, a (q.1, t) * v t q.2
  have hb : ∑ q, b q • X q.1 q.2 = 0 := by
    rw [Fintype.sum_prod_type] at ha ⊢
    refine Eq.trans ?_ ha
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [b, rationalColumns, Matrix.of_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
  have hz := Fintype.linearIndependent_iff.mp hX b hb
  apply Fintype.linearIndependent_iff.mp hv (fun t => a (p.1, t)) _ p.2
  funext j
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using hz (p.1, j)

private theorem IndependentEntries.column (hX : IndependentEntries X) (j : Fin n) :
    LinearIndependent ℚ (fun i => X i j) :=
  hX.comp (fun i => (i, j)) (fun _ _ h => congrArg Prod.fst h)

/-- Under the width bound, any row-rank defect activates the block theorem.
Choose a basis of its column subspace, retaining the entire row subspace. -/
private theorem WaldschmidtMasser.block (wm : WaldschmidtMasser L)
    {M : Matrix (Fin m) (Fin n) F} (hL : ∀ i j, M i j ∈ L)
    (hr : M.rank < m) (hn : m * (m - 1) < n) :
    ∃ (U : Submodule ℚ (Fin m → ℚ)) (k : ℕ) (v : Fin k → Fin n → ℚ),
      (∃ u ∈ U, u ≠ 0) ∧ 0 < k ∧ LinearIndependent ℚ v ∧
      m * n < finrank ℚ U * n + m * k ∧
      ∀ u ∈ U, ∀ t, ∑ i, u i • rationalColumns M v i t = 0 := by
  have hsmall : M.rank * (m + n) < m * n := by
    have h₁ := (Nat.mul_le_mul_left m (Nat.le_sub_one_of_lt hr)).trans_lt hn
    have h₂ := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hr)
    rw [Nat.succ_mul] at h₂
    rw [Nat.mul_add, Nat.mul_comm M.rank m]
    omega
  obtain ⟨U, V, hsize, hzero⟩ := wm M (by omega) (by omega) hL hsmall
  have hU : U ≠ ⊥ := by
    intro h
    have hV : finrank ℚ V ≤ n := by simpa using V.finrank_le
    rw [h, finrank_bot, zero_mul, zero_add] at hsize
    exact (Nat.not_lt_of_le (Nat.mul_le_mul_left m hV)) hsize
  have hV : 0 < finrank ℚ V := by
    by_contra! h
    have hu : finrank ℚ U ≤ m := by simpa using U.finrank_le
    rw [Nat.eq_zero_of_le_zero h, mul_zero, add_zero] at hsize
    exact (Nat.not_lt_of_le (Nat.mul_le_mul_right n hu)) hsize
  let B := finBasis ℚ V
  exact ⟨U, _, V.subtype ∘ B, U.ne_bot_iff.mp hU, hV,
    B.linearIndependent.map' V.subtype V.ker_subtype, hsize,
    fun u hu t => hzero u hu _ (B t).property⟩

/-- A sufficiently wide logarithm matrix with jointly independent entries
has full row rank over the ambient field. -/
theorem WaldschmidtMasser.rank_eq (wm : WaldschmidtMasser L)
    (hL : ∀ i j, X i j ∈ L) (hX : IndependentEntries X) (hn : d * (d - 1) < n) :
    X.rank = d := by
  refine le_antisymm X.rank_le_height (le_of_not_gt fun hr => ?_)
  obtain ⟨_, _, _, ⟨u, hu, hne⟩, hk, hv, _, hz⟩ := wm.block hL hr hn
  let t := (⟨0, hk⟩ : Fin _)
  exact hne (funext <| Fintype.linearIndependent_iff.mp ((hX.compress hv).column t) u (hz u hu t))

omit [CharZero F] in
private theorem row_eq_zero_of_rank_eq {β : Fin d → F} (hr : X.rank = d)
    (hz : ∀ j, ∑ i, β i * X i j = 0) : β = 0 := by
  have h : LinearIndependent F X.row := by
    rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin, Set.finrank,
      ← X.rank_eq_finrank_span_row, hr]
  refine funext (Fintype.linearIndependent_iff.mp h β ?_)
  funext j
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply, Pi.zero_apply]
    using hz j

private theorem combine_vecMul (β : Fin d → F) (t : Fin k) :
    ∑ j, v t j • (β ᵥ* X) j = ∑ i, β i * rationalColumns X v i t := by
  simp only [vecMul, dotProduct, rationalColumns, Matrix.of_apply, Finset.smul_sum,
    Finset.mul_sum, mul_smul_comm]
  rw [Finset.sum_comm]

/-- It suffices for a row combination to vanish on a sufficiently large family
of independent rational column directions. -/
theorem WaldschmidtMasser.eq_zero_on_directions (wm : WaldschmidtMasser L)
    (hL : ∀ i j, X i j ∈ L) (hX : IndependentEntries X) (hv : LinearIndependent ℚ v)
    (hk : d * (d - 1) < k) {β : Fin d → F} (hz : ∀ t, ∑ j, v t j • (β ᵥ* X) j = 0) :
    β = 0 := by
  apply row_eq_zero_of_rank_eq (wm.rank_eq (rationalColumns_mem hL v) (hX.compress hv) hk)
  intro t
  rw [← combine_vecMul, hz]

/-- Additive-character case: the rational kernel of the output row has
codimension at most `finrank ℚ E`, even when `E` is unrelated to `L`. -/
theorem WaldschmidtMasser.eq_zero_of_finiteDimensional (wm : WaldschmidtMasser L)
    (hL : ∀ i j, X i j ∈ L) (hX : IndependentEntries X)
    (E : Submodule ℚ F) [FiniteDimensional ℚ E] (hn : finrank ℚ E + d * (d - 1) < n)
    {β : Fin d → F} (hβ : ∀ j, (β ᵥ* X) j ∈ E) : β = 0 := by
  let f := Fintype.linearCombination ℚ (β ᵥ* X)
  have hle : LinearMap.range f ≤ E := by
    rintro _ ⟨w, rfl⟩
    unfold f
    rw [Fintype.linearCombination_apply]
    exact E.sum_mem fun j _ => E.smul_mem (w j) (hβ j)
  have hdim := Submodule.finrank_mono hle
  have hnull := f.finrank_range_add_finrank_ker
  rw [finrank_pi, Fintype.card_fin] at hnull
  let B := finBasis ℚ f.ker
  exact wm.eq_zero_on_directions hL hX (B.linearIndependent.map' f.ker.subtype f.ker.ker_subtype)
    (by omega) (fun t => (B t).property)

/-- When projection on the extra coordinate kills no nonzero row form,
the row space of the zero block is at most one-dimensional. -/
private theorem extra_coord_bound (U : Submodule ℚ (Fin (d + 1) → ℚ))
    (h : ∀ u ∈ U, u 0 = 0 → u = 0) : finrank ℚ U ≤ 1 := by
  let e : U →ₗ[ℚ] ℚ := (LinearMap.proj 0).comp U.subtype
  have he : Function.Injective e := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun u hu => Subtype.ext (h u u.property hu)
  simpa using LinearMap.finrank_le_finrank_of_injective he

/-- Multiplicative-character case: adjoining a logarithmic row `β ᵥ* X`
forces the coefficients of the row to be rational. We put the extra row first. -/
theorem WaldschmidtMasser.coefficients_rational (wm : WaldschmidtMasser L)
    (hL : ∀ i j, X i j ∈ L) (hX : IndependentEntries X) (hn : d * (d + 1) < n)
    {β : Fin d → F} (hβ : ∀ j, (β ᵥ* X) j ∈ L) :
    ∃ q : Fin d → ℚ, β = fun i => (q i : F) := by
  let A : Matrix (Fin (d + 1)) (Fin d) F :=
    Matrix.of (Fin.cons (α := fun _ => Fin d → F) β (1 : Matrix (Fin d) (Fin d) F))
  have h0 (j) : (A * X) 0 j = (β ᵥ* X) j := rfl
  have hs (i : Fin d) (j) : (A * X) i.succ j = X i j := by
    have hrow : A i.succ = (1 : Matrix (Fin d) (Fin d) F) i :=
      Fin.cons_succ (α := fun _ => Fin d → F) β (1 : Matrix (Fin d) (Fin d) F) i
    rw [Matrix.mul_apply, hrow, ← Matrix.mul_apply, Matrix.one_mul]
  have hm : ∀ i j, (A * X) i j ∈ L := by
    intro i j
    cases i using Fin.cases with
    | zero => rw [h0]; exact hβ j
    | succ i => rw [hs]; exact hL i j
  have hr : (A * X).rank < d + 1 :=
    Nat.lt_succ_of_le ((A.rank_mul_le_right X).trans X.rank_le_height)
  obtain ⟨U, k, v, ⟨u, hu, hne⟩, hk, hv, hsize, hz⟩ :=
    wm.block hm hr (by simpa only [Nat.add_sub_cancel, Nat.mul_comm (d + 1) d] using hn)
  have hrel (w) (hw : w ∈ U) (t) :
      w 0 • (∑ i, β i * rationalColumns X v i t) +
        ∑ i, w i.succ • rationalColumns X v i t = 0 := by
    have h := hz w hw t
    rw [Fin.sum_univ_succ] at h
    simp only [rationalColumns, Matrix.of_apply, h0, hs] at h
    rw [combine_vecMul] at h
    exact h
  have hY := hX.compress hv
  have hproj (w) (hw : w ∈ U) (hw0 : w 0 = 0) : w = 0 := by
    let t : Fin k := ⟨0, hk⟩
    have h := hrel w hw t
    rw [hw0, zero_smul, zero_add] at h
    have hw' := Fintype.linearIndependent_iff.mp (hY.column t) (fun i => w i.succ) h
    funext i
    cases i using Fin.cases with
    | zero => exact hw0
    | succ i => exact hw' i
  have hwide : d * n < (d + 1) * k := by
    have h := Nat.mul_le_mul_right n (extra_coord_bound U hproj)
    rw [one_mul] at h
    rw [Nat.add_mul, one_mul] at hsize
    omega
  have hk' : d * (d - 1) < k := by
    apply Nat.lt_of_mul_lt_mul_left (a := d + 1)
    refine lt_of_le_of_lt ?_ hwide
    rw [← Nat.mul_assoc, Nat.mul_comm (d + 1) d, Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    rw [Nat.mul_comm]
    exact (Nat.mul_le_mul_right _ (Nat.sub_le d 1)).trans hn.le
  have hcoeff : (fun i => (u 0 : F) * β i + (u i.succ : F)) = 0 := by
    apply row_eq_zero_of_rank_eq (wm.rank_eq (rationalColumns_mem hL v) hY hk')
    intro t
    simpa only [Rat.smul_def, Finset.mul_sum, add_mul, Finset.sum_add_distrib, mul_assoc]
      using hrel u hu t
  have hu0 : u 0 ≠ 0 := fun h => hne (hproj u hu h)
  refine ⟨fun i => -u i.succ / u 0, ?_⟩
  funext i
  rw [Rat.cast_div, Rat.cast_neg, eq_div_iff (Rat.cast_ne_zero.mpr hu0), mul_comm,
    ← add_eq_zero_iff_eq_neg]
  exact congrFun hcoeff i

end
end TorsionFields.Rigidity
