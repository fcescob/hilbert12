import Research.Geometry.Anchor
import Research.Geometry.AnchorFrameEigen

/-! Weighted arithmetic anchors and nonresonant returns on the smooth generic
étale open. The convergence prime and the prime used to read the weights
need not coincide. -/
noncomputable section
namespace TorsionFields.Geometry.Model
open AlgebraicGeometry CategoryTheory Module Filter SplitValuations SplitPlaceTransport
open scoped Classical

variable {K D : Type} [Field K] [NumberField K] [Algebra K ℂ] [Field D] [NumberField D]
  [Algebra K D] {Y : Model K} [IsProper Y.π] {U : Y.X.Opens} [Smooth (U.ι ≫ Y.π)]

section Frame
variable [IsGalois ℚ D] {Z : Y.Pt D}
  (he : Y.GenericEtaleOn U) (i : D →ₐ[K] ℂ)
  (ho : Y.FiniteOrbit (Y.change i Z)) (hZ : Y.tangentPoint Z ∈ U)
  {J : Type} [Fintype J] [DecidableEq J] (B : Basis J D (Y.TangentSpace Z))
  (χ : J → Y.returnSubmonoid Z →* Dˣ)
  (hχ : ∀ k, (Y.tangentVector Z (B k)).Eigen (IdealCharacter.ofSubmonoid (χ k)))
include he ho hZ hχ

/-- Use a single tower and a common signed level for the whole basis. The
split grid then replaces the numerators by allowed indicator weights. -/
theorem GenericEtaleOn.nonempty_weightedFrame (j : Emb K → K →ₐ[ℚ] D)
    (hj : ∀ τ, (i.restrictScalars ℚ).comp (j τ) = τ) : Nonempty (Y.WeightedFrame Z i) := by
  have hinj : Function.Injective j :=
    Function.LeftInverse.injective (g := fun σ => (i.restrictScalars ℚ).comp σ) hj
  obtain ⟨p, hp, -, ι, v, m, -, -, -, hu, -, ht, b, n, hw⟩ :=
    he.exists_split_weight_data i ho hZ B χ hχ j hinj 1
  have hf := (Y.finite_orbit_change i Z).mp ho
  have hc := Y.eventually_exists_diagonal_splitChart Z hf U hZ he B χ hχ
  have hb (k : J) := (hw k).1
  obtain ⟨A, hA⟩ := exists_allowed_of_splitCharts i j hj χ m hf hc b n hb (fun k => (hw k).2)
  exact ⟨WeightedFrame.mk J B χ hχ j hj m b hb A (fun k => (hA k).1) (fun k => (hA k).2)
    p ι v hu ht⟩

/-- At one split prime every diagonal entry of its own prime operator is
`p` times a unit. Thus a monomial of degree at least two cannot have the
same valuation as a linear term. -/
theorem GenericEtaleOn.hasNonresonantReturn_of_basis : Y.HasNonresonantReturn Z := by
  have hf := (Y.finite_orbit_change i Z).mp ho
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (Y.eventually_exists_diagonal_splitChart Z hf U hZ he B χ hχ)
  obtain ⟨p, hp, hs, ⟨W, hW⟩, -, -⟩ :=
    exists_split (Finset.range N) (∅ : Finset (Place K)) (∅ : Finset (Place D))
  obtain ⟨C, A, ha⟩ := hN p.val (Nat.le_of_not_gt (Finset.mem_range.not.mp hp)) (embedding hs hW)
  refine ⟨J, inferInstance, inferInstance, B, C.prime, fun k => (χ k C.prime).val,
    Y.tangentMatrix_of_geometric_eigen Z B χ hχ C.prime, ?_⟩
  refine LinearizedJets.nonresonant_of_valuation (W.valuation D) (q := WithZero.exp (-1 : ℤ))
    WithZero.exp_pos ?_ ?_
  · rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
    exact neg_lt_zero.mpr zero_lt_one
  · intro k
    have hpos := (SplitPlaceTransport.dvd_iff hs hW (ha C.prime k)).mp ⟨_, A.slope k⟩
    have hlt : ¬2 ≤ ord W (χ k C.prime) := by
      rw [← sq_dvd_iff hs hW (ha C.prime k), A.slope, pow_two,
        mul_dvd_mul_iff_left PadicInt.prime_p.ne_zero]
      exact fun h => PadicInt.prime_p.not_isUnit (isUnit_of_dvd_unit h (A.isUnit k))
    exact (ord_eq_iff W (χ k C.prime) 1).mp (by omega)

end Frame

/-- A nonresonant return exists over the frame's own coefficient field. -/
theorem WeightedFrame.hasNonresonantReturn [IsGalois ℚ D] {Z : Y.Pt D} {i : D →ₐ[K] ℂ}
    (F : Y.WeightedFrame Z i) (he : Y.GenericEtaleOn U)
    (ho : Y.FiniteOrbit (Y.change i Z)) (hZ : Y.tangentPoint Z ∈ U) : Y.HasNonresonantReturn Z :=
  he.hasNonresonantReturn_of_basis i ho hZ F.basis F.χ F.eigen

namespace GenericEtaleOn
variable (he : Y.GenericEtaleOn U)
include he

/-- For an already chosen model of the point one can enlarge the field
without changing its specified embedding into `ℂ`. -/
theorem exists_hasNonresonantReturn {P : Y.Pt D} (i : D →ₐ[K] ℂ)
    (ho : Y.FiniteOrbit (Y.change i P)) (hP : Y.tangentPoint P ∈ U) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra K E) (_ : IsGalois ℚ E)
      (u : D →ₐ[K] E) (t : E →ₐ[K] ℂ), t.comp u = i ∧ Y.HasNonresonantReturn (Y.change u P) := by
  obtain ⟨E, hE, hN, hK, hg, u, t, -, hu, -, B, χ, hχ⟩ := he.exists_galois_eigenbasis i ho hP
  refine ⟨E, hE, hN, hK, hg, u, t, hu, he.hasNonresonantReturn_of_basis t ?_ ?_ B χ hχ⟩
  · rwa [← Y.change_comp, hu]
  · rwa [Y.tangentPoint_change]

/-- Every finite orbit meeting the smooth generic étale open has an
arithmetic anchor over a finite Galois number field. -/
theorem exists_hasRows {P : Y.Pt ℂ} (ho : Y.FiniteOrbit P) (hP : Y.tangentPoint P ∈ U) :
    ∃ S, Y.HasRows P S := by
  obtain ⟨L, hL, Q, hQ⟩ := Y.defined_of_finiteOrbit ho
  have : NumberField L := NumberField.of_module_finite K L
  have hU : Y.tangentPoint Q ∈ U := by rwa [← Y.tangentPoint_change Q L.val, hQ]
  obtain ⟨E, hE, hN, hK, hg, u, t, j, hu, hj, B, χ, hχ⟩ :=
    he.exists_galois_eigenbasis L.val (hQ.symm ▸ ho) hU
  have hZ : Y.change t (Y.change u Q) = P := by rw [← Y.change_comp, hu, hQ]
  obtain ⟨F⟩ := he.nonempty_weightedFrame t (hZ.symm ▸ ho)
    (by rwa [Y.tangentPoint_change]) B χ hχ j hj
  exact ⟨Set.range F.row, E, hE, hN, hK, hg, t, Y.change u Q, F, hZ, rfl⟩

end GenericEtaleOn

#print axioms GenericEtaleOn.nonempty_weightedFrame
#print axioms WeightedFrame.hasNonresonantReturn
#print axioms GenericEtaleOn.exists_hasNonresonantReturn
#print axioms GenericEtaleOn.exists_hasRows
end TorsionFields.Geometry.Model
