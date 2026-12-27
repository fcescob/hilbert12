import Research.Geometry.TowerCharacters
import Research.Geometry.ChartTangentSeparateGlobal
import Research.Geometry.TowerSplitTest

/-! Read the geometric eigencharacters on the same inverse tower and at the
same level as the tangent representation. -/
noncomputable section
namespace TorsionFields.Geometry.Model
open Hilbert12 NumberField Filter AlgebraicGeometry CategoryTheory
open scoped Classical Topology

variable {K D : Type} [Field K] [NumberField K] [Field D] [Algebra K D]
  {J : Type} [Fintype J] [DecidableEq J] {Y : Model K} {Z : Y.Pt D}
  (B : Module.Basis J D (Y.TangentSpace Z)) (χ : J → Y.returnSubmonoid Z →* Dˣ)
  (hχ : ∀ k, (Y.tangentVector Z (B k)).Eigen (IdealCharacter.ofSubmonoid (χ k)))
  {p : ℕ} [Fact p.Prime] {ι : D →+* ℚ_[p]}

include hχ

/-- The diagonal entry indexed by `k` is the specified character, including
when several characters coincide. -/
lemma tendsto_character_of_tangentMatrix {l : Filter (Y.returnSubmonoid Z)}
    (ht : Tendsto (fun a => (Y.tangentMatrix Z B a).map ι) l (𝓝 1)) (k : J) :
    Tendsto (fun a => ι (χ k a).val) l (𝓝 1) := by
  have h := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp ht k) k
  simpa only [Y.tangentMatrix_of_geometric_eigen Z B χ hχ,Matrix.map_apply,
    Matrix.diagonal_apply_eq,Matrix.one_apply_eq] using h

variable [Algebra K ℂ] [IsProper Y.π] [NumberField D] (i : D →ₐ[K] ℂ) {v : Place K}

/-- Any good split chart supplies a common topology of convergence, regardless
of how its formal parameters compare with the eigenbasis. -/
theorem SplitChart.tendsto_character_towerFilter {I : Type} [Fintype I]
    (C : Y.SplitChart Z ι v I) {U : Y.X.Opens} [Smooth (U.ι ≫ Y.π)]
    (he : Y.GenericEtaleOn U) (hU : C.projection C.y ∈ U) (k : J) :
    Tendsto (fun a => ι (χ k a).val) (Y.towerFilter (Y.change i Z) v (Y.returnSubmonoid Z)) (𝓝 1) :=
  tendsto_character_of_tangentMatrix B χ hχ (C.tendsto_tangentMatrix_towerFilter i he hU B) k

/-- Each denominator and numerator can be chosen independently, without
changing the field of coefficients, the embedding, or the modulus. -/
theorem weightLaw_of_tangentMatrix_tendsto [IsGalois ℚ D] {m : Modulus K}
    (ho : Y.FiniteOrbit (Y.change i Z)) (hu : Y.UnramifiedTower (Y.change i Z) v m)
    (hs : m.realPlaces = Finset.univ) (hc : ContainsRay (Y.returnSubmonoid Z) m)
    (j : Emb K → K →ₐ[ℚ] D) (hm : m.finite ≤ Ideal.span {(p : 𝓞 K)}) (hp : 2 < p)
    (hj : Function.Injective j) (ht : Tendsto (fun a => (Y.tangentMatrix Z B a).map ι)
      (Y.towerFilter (Y.change i Z) v (Y.returnSubmonoid Z)) (𝓝 1)) :
    (∀ k, Tendsto (fun a => ι (χ k a).val)
      (Y.towerFilter (Y.change i Z) v (Y.returnSubmonoid Z)) (𝓝 1)) ∧
    ∃ (b : J → ℕ) (n : J → Emb K → ℤ), ∀ k, 0 < b k ∧
      ((IdealCharacter.ofSubmonoid (χ k)).restrictAway m).WeightLaw j (b k) (n k) := by
  have h := tendsto_character_of_tangentMatrix B χ hχ ht
  choose b n hn using fun k => Y.weightLaw_of_tendsto ho hu hs hc ι j hm hp hj (χ k) (h k)
  exact ⟨h,b,n,hn⟩

#print axioms tendsto_character_of_tangentMatrix
#print axioms SplitChart.tendsto_character_towerFilter
#print axioms weightLaw_of_tangentMatrix_tendsto
end TorsionFields.Geometry.Model
