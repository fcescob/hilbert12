import Research.Geometry.ChartTangentSeparate
import Research.Geometry.SplitChartExistencePlaces

/-! Choose one separating return for each pair of distinct characters.
A single bound then works for all embeddings, all split charts, and all
returns, without a bound on the denominators of the comparison matrix. -/
noncomputable section
namespace TorsionFields.Geometry
open Filter SplitPlaceTransport Rigidity.Chart
open scoped Classical NumberField

variable {I J D : Type} [Field D] [NumberField D]

namespace ChartTangent

/-- Uniform in the embedding, via the places at which `x` and its inverse
are integral. -/
theorem eventually_padic_unit {x : D} (hx : x ≠ 0) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (ι : D →+* ℚ_[p]),
      ∃ t : ℤ_[p], IsUnit t ∧ PadicInt.Coe.ringHom t = ι x := by
  filter_upwards [eventually_center (PlaceLocal.eventually_integral x),
    eventually_center (PlaceLocal.eventually_integral x⁻¹)] with p h₁ h₂ _ ι
  obtain ⟨a, ha⟩ := h₁ ι
  obtain ⟨b, hb⟩ := h₂ ι
  have h (r : PlaceLocal.Local (center ι)) :
      PadicInt.Coe.ringHom (localMap ι r) = ι (PlaceLocal.incl (center ι) r) :=
    RingHom.congr_fun (localMap_generic ι) r
  refine ⟨localMap ι a, ?_, (h a).trans (congrArg ι ha)⟩
  have he : localMap ι a * localMap ι b = 1 := by
    apply Subtype.ext
    change PadicInt.Coe.ringHom (localMap ι a * localMap ι b) = PadicInt.Coe.ringHom (1 : ℤ_[p])
    rw [map_mul, h, h, ha, hb, ← map_mul, mul_inv_cancel₀ hx, map_one, map_one]
  exact isUnit_of_dvd_unit ⟨_, he.symm⟩ isUnit_one

/-- Finite separation of a possibly infinite family of joint eigenvalues. -/
theorem eventually_separated [Finite J] (d : I → J → D) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (ι : D →+* ℚ_[p]),
      Separated (fun i j => ι (d i j)) := by
  have h (j k : J) : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (ι : D →+* ℚ_[p]),
      (∀ i, ι (d i j) = ι (d i k)) ∨ ∃ (i : I) (t : ℤ_[p]),
        IsUnit t ∧ PadicInt.Coe.ringHom t = ι (d i j) - ι (d i k) := by
    by_cases he : ∀ i, d i j = d i k
    · exact Eventually.of_forall fun _ _ ι => Or.inl fun i => congrArg ι (he i)
    obtain ⟨i, hi⟩ := not_forall.mp he
    filter_upwards [eventually_padic_unit (sub_ne_zero.mpr hi)] with p hp _ ι
    obtain ⟨t, ht, ht'⟩ := hp ι
    exact Or.inr ⟨i, t, ht, ht'.trans (map_sub ι _ _)⟩
  filter_upwards [eventually_all.mpr fun j => eventually_all.mpr (h j)] with p hp _ ι j k
  exact hp j k ι

end ChartTangent

namespace Model
variable {K : Type} [Field K] [NumberField K] [Algebra K D]
  [Fintype J] [DecidableEq J] (Y : Model K) (P : Y.Pt D)
  (B : Module.Basis J D (Y.TangentSpace P))

omit [NumberField D] in
/-- An eigenbasis in the geometric sense has a diagonal return matrix in
exactly the same order as the given characters. -/
lemma tangentMatrix_of_geometric_eigen (χ : J → Y.returnSubmonoid P →* Dˣ)
    (he : ∀ j, (Y.tangentVector P (B j)).Eigen (IdealCharacter.ofSubmonoid (χ j)))
    (a : Y.returnSubmonoid P) :
    Y.tangentMatrix P B a = Matrix.diagonal (fun j => (χ j a).val) := by
  have h (j) : Y.tangentAction P a (B j) = (χ j a).val • B j := by
    have hj := (Y.tangentVector_eigen_iff P (B j) (IdealCharacter.ofSubmonoid (χ j))
      le_rfl).mp (he j) a.val a.property
    rw [IdealCharacter.ofSubmonoid_apply _ _ a.property] at hj
    exact hj
  ext i j
  rw [tangentMatrix_apply, LinearMap.toMatrix_apply, h, map_smul,
    Module.Basis.repr_self, Finsupp.smul_apply, smul_eq_mul, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst i; simp
  · simp [hij]

variable (d : Y.returnSubmonoid P → J → D)
  (hd : ∀ a, Y.tangentMatrix P B a = Matrix.diagonal (d a))

include hd in
omit [NumberField D] in
theorem SplitChart.diagonalize_of_separated {p : ℕ} [Fact p.Prime]
    {ι : D →+* ℚ_[p]} {v : Place K} (C : Y.SplitChart P ι v J)
    (hs : ChartTangent.Separated (fun a j => ι (d a j))) :
    ∃ (U : (Matrix J J ℤ_[p])ˣ) (μ : Y.returnSubmonoid P → J → ℤ_[p]),
      ∀ a, (∀ j, PadicInt.Coe.ringHom (μ a j) = ι (d a j)) ∧
        U⁻¹.val * jacobian (C.series a) * U.val = Matrix.diagonal (μ a) := by
  refine ChartTangent.diagonalize (fun a => jacobian (C.series a)) _ (C.comparison B)
    (C.comparison_isUnit B) (fun a => ?_) hs
  rw [C.comparison_intertwines, hd, ChartTangent.map_diagonal]
  rfl

include hd in
/-- The excluded rational primes depend only on the fixed global characters.
The integral frame is simultaneous and can depend on the given split chart. -/
theorem eventually_split_diagonal :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (ι : D →+* ℚ_[p]) (v : Place K)
      (C : Y.SplitChart P ι v J),
      ∃ (U : (Matrix J J ℤ_[p])ˣ) (μ : Y.returnSubmonoid P → J → ℤ_[p]),
        ∀ a, (∀ j, PadicInt.Coe.ringHom (μ a j) = ι (d a j)) ∧
          U⁻¹.val * jacobian (C.series a) * U.val = Matrix.diagonal (μ a) := by
  filter_upwards [ChartTangent.eventually_separated d] with p hp _ ι v C
  exact SplitChart.diagonalize_of_separated Y P B d hd C (hp ι)

include hd in
theorem cofinite_split_diagonal :
    ∀ᶠ v : Place K in cofinite, ∀ (p : ℕ) [Fact p.Prime] (ι : D →+* ℚ_[p])
      (C : Y.SplitChart P ι v J),
      ∃ (U : (Matrix J J ℤ_[p])ˣ) (μ : Y.returnSubmonoid P → J → ℤ_[p]),
        ∀ a, (∀ j, PadicInt.Coe.ringHom (μ a j) = ι (d a j)) ∧
          U⁻¹.val * jacobian (C.series a) * U.val = Matrix.diagonal (μ a) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Y.eventually_split_diagonal P B d hd)
  have hb : ∀ᶠ v : Place K in cofinite, N < norm v := by
    rw [eventually_cofinite]
    simpa only [Set.compl_ofPred, not_lt, norm, Ideal.absNorm_apply, Submodule.cardQuot_apply]
      using Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le (S := 𝓞 K) N
  filter_upwards [hb] with v hv p _ ι C
  exact hN p (C.norm_eq ▸ hv.le) ι v C

end Model

#print axioms ChartTangent.eventually_separated
#print axioms Model.tangentMatrix_of_geometric_eigen
#print axioms Model.SplitChart.diagonalize_of_separated
#print axioms Model.eventually_split_diagonal
#print axioms Model.cofinite_split_diagonal
end TorsionFields.Geometry
