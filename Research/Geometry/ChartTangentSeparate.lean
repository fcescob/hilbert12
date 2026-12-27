import Research.Geometry.ChartTangentSeparateLattice
import Research.Geometry.ChartTangent

/-! Simultaneous integral diagonalization from a rational comparison and
unit separation of distinct joint characters. The rational comparison itself
need not preserve either integral lattice. -/
noncomputable section
namespace TorsionFields.Geometry.ChartTangent
open Matrix
open scoped Classical

variable {I J : Type} [Fintype J] [DecidableEq J] {p : ℕ} [Fact p.Prime]
local notation "κ" => (PadicInt.Coe.ringHom (p := p))

omit [DecidableEq J] in
/-- Divide a nonzero column by an entry of largest norm. The resulting
integral column has a specified coordinate equal to one. -/
private lemma primitive_column (v : J → ℚ_[p]) (hv : v ≠ 0) :
    ∃ (c : ℚ_[p]) (u : J → ℤ_[p]) (k : J), c ≠ 0 ∧ u k = 1 ∧ v = c • (κ ∘ u) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
  obtain ⟨k, _, hk⟩ := Finset.univ.exists_max_image (fun k => ‖v k‖) ⟨j, Finset.mem_univ _⟩
  have hpos : 0 < ‖v k‖ := (norm_pos_iff.mpr hj).trans_le (hk _ (Finset.mem_univ j))
  have hn := norm_pos_iff.mp hpos
  let u (l : J) : ℤ_[p] := ⟨v l / v k, by
    rw [norm_div, div_le_one hpos]
    exact hk _ (Finset.mem_univ l)⟩
  refine ⟨v k, u, k, hn, Subtype.ext (div_self hn), ?_⟩
  funext l
  change v l = v k * (v l / v k)
  rw [mul_div_cancel₀ _ hn]

/-- Normalize all columns. Reading the eigenvalue at the unit coordinate
proves integrality simultaneously for every operator. -/
private lemma primitive_eigenmatrix (M : I → Matrix J J ℤ_[p]) (d : I → J → ℚ_[p])
    (C : Matrix J J ℚ_[p]) (hC : IsUnit C)
    (he : ∀ i, (M i).map κ * C = C * Matrix.diagonal (d i)) :
    ∃ (A : Matrix J J ℤ_[p]) (μ : I → J → ℤ_[p]), A.det ≠ 0 ∧
      (∀ i j, κ (μ i j) = d i j) ∧ ∀ i, M i * A = A * Matrix.diagonal (μ i) := by
  have hn (j : J) : C.col j ≠ 0 := by
    intro h
    have hs : C *ᵥ Pi.single j 1 = C *ᵥ 0 := by rw [mulVec_single_one, h, mulVec_zero]
    exact one_ne_zero (Pi.single_eq_zero_iff.mp ((mulVec_injective_of_isUnit hC) hs))
  choose c u k hc hu hcol using fun j => primitive_column (C.col j) (hn j)
  let A : Matrix J J ℤ_[p] := Matrix.of fun l j => u j l
  have hm : C = A.map κ * Matrix.diagonal c := by
    ext l j
    rw [mul_diagonal, mul_comm]
    exact congrFun (hcol j) l
  have hdet : A.det ≠ 0 := by
    rw [hm, isUnit_iff_isUnit_det, det_mul, IsUnit.mul_iff] at hC
    intro h
    apply hC.1.ne_zero
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, h, map_zero]
  have hv (i : I) (j l : J) : κ ((M i *ᵥ u j) l) = d i j * κ (u j l) := by
    have h := (eigenColumns_iff _ _ _).mp (he i) j
    rw [hcol, mulVec_smul, smul_comm (d i j)] at h
    have h' := smul_right_injective (J → ℚ_[p]) (hc j) h
    rw [RingHom.map_mulVec]
    exact congrFun h' l
  let μ (i : I) (j : J) := (M i *ᵥ u j) (k j)
  have hμ (i : I) (j : J) : κ (μ i j) = d i j := by
    rw [show μ i j = _ from rfl, hv, hu, map_one, mul_one]
  refine ⟨A, μ, hdet, hμ, fun i => (eigenColumns_iff _ _ _).mpr ?_⟩
  intro j
  funext l
  apply Subtype.ext
  change κ ((M i *ᵥ u j) l) = κ (μ i j * u j l)
  rw [hv, map_mul, hμ]

/-- Distinct joint characters need only be distinguishable by one operator
modulo `p`; the witnessing operator may depend on the pair of labels. -/
def Separated (d : I → J → ℚ_[p]) : Prop :=
  ∀ j k, (∀ i, d i j = d i k) ∨ ∃ (i : I) (t : ℤ_[p]), IsUnit t ∧ κ t = d i j - d i k

/-- An integral simultaneous eigenbasis in the original order, including
multiplicities. There is no finiteness assumption on `I`. -/
theorem diagonalize (M : I → Matrix J J ℤ_[p]) (d : I → J → ℚ_[p])
    (C : Matrix J J ℚ_[p]) (hC : IsUnit C)
    (he : ∀ i, (M i).map κ * C = C * Matrix.diagonal (d i)) (hs : Separated d) :
    ∃ (U : (Matrix J J ℤ_[p])ˣ) (μ : I → J → ℤ_[p]),
      ∀ i, (∀ j, κ (μ i j) = d i j) ∧ U⁻¹.val * M i * U.val = Matrix.diagonal (μ i) := by
  obtain ⟨A, μ, hd, hμ, hA⟩ := primitive_eigenmatrix M d C hC he
  have hi : Function.Injective κ := fun _ _ h => Subtype.ext h
  have hs' (j k) : (∀ i, μ i j = μ i k) ∨ ∃ i, IsUnit (μ i j - μ i k) := by
    rcases hs j k with h | ⟨i, t, ht, ht'⟩
    · exact Or.inl (fun i => hi (by rw [hμ, hμ, h]))
    · right
      have heq : μ i j - μ i k = t := hi (by rw [map_sub, hμ, hμ, ht'])
      exact ⟨i, heq.symm ▸ ht⟩
  obtain ⟨U, hU⟩ := saturated_basis M μ hs' PadicInt.maximalIdeal_eq_span_p
    (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) A hd hA
  exact ⟨U, μ, fun i => ⟨hμ i, hU i⟩⟩

#print axioms diagonalize
end TorsionFields.Geometry.ChartTangent
